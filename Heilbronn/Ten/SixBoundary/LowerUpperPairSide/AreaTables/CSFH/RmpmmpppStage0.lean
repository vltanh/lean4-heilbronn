module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(602577/1000000)), ((264237/1000000),(55223/62500)), ((365581/500000),(1)), ((119863/1000000),(689673/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(32898787259/40000000000)⟩, ⟨areaIndex (2,4,9),false,(17117/40000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(17117/40000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(12039905583/20000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (32898787259/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12039905583/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (8079835297/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 0 2 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (4,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,2,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,3,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,5) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,8,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 8 2 3 4 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 9 2 4 7 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 7 0 3 4 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,2,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .fan (0,4,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,4,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,8,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,2,3,4)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 7 2 3 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,2,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 40, 22],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 35, 22],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 41, 36],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[50, 38, 47, 44, 14],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[46, 38, 45, 40, 11],⟨areaIndex (0,2,8),true,(168699/1000000)⟩⟩, .regular ⟨.polynomial 4,[46, 24, 0, 27, 2],⟨areaIndex (0,2,7),true,(7209/62500)⟩⟩,
   .regular ⟨.polynomial 5,[29, 25, 28, 26, 3],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 6,[49, 23, 45, 31, 10],⟨areaIndex (0,3,9),true,(147131/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[35, 24, 32, 25, 11],⟨areaIndex (3,5,9),true,(42759/250000)⟩⟩, .regular ⟨.polynomial 8,[44, 30, 43, 32, 18],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 31, 44, 35, 8],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 45, 23, 52, 30, 46, 10],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(119291/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩,
   ⟨areaIndex (3,5,9),true,(42759/250000)⟩, ⟨areaIndex (0,3,9),true,(147131/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(7209/62500)⟩, ⟨areaIndex (0,2,8),true,(168699/1000000)⟩, ⟨areaIndex (0,2,5),true,(94949/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[53, 24, 47, 31, 8, 25, 14],⟨areaIndex (0,7,8),true,(93039/1000000)⟩⟩, .regular ⟨.polynomial 12,[41, 45, 51, 31, 54, 27, 23],⟨areaIndex (4,7,9),true,(28491/250000)⟩⟩,
   .regular ⟨.polynomial 13,[50, 48, 3],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 14,[49, 2, 28],⟨areaIndex (0,4,7),true,(279039/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 29, 28],⟨areaIndex (4,5,7),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 16,[48],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 17,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[46],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 18,[43],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[30, 43, 5, 15, 13, 45, 37],⟨areaIndex (3,7,9),true,(9871/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[31, 43, 56, 17, 30, 23],⟨areaIndex (2,8,9),false,(35617/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[32, 44, 57, 18, 8, 51],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(51793/500000)⟩, ⟨areaIndex (2,8,9),false,(35617/62500)⟩, ⟨areaIndex (3,7,9),true,(9871/100000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(72161/250000)⟩, ⟨areaIndex (0,4,7),true,(279039/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (4,7,9),true,(28491/250000)⟩, ⟨areaIndex (0,7,8),true,(93039/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[33, 45, 58, 19, 16, 48, 40],⟨areaIndex (3,8,9),true,(110131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[33, 43, 57, 19, 61, 50, 0],⟨areaIndex (3,7,8),true,(30193/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[33, 2, 60, 62, 36, 5],⟨areaIndex (2,3,8),false,(331367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[34, 3, 61, 63, 36, 55],⟨areaIndex (2,4,8),false,(5909/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[35, 4, 62, 64, 60, 6, 14],⟨areaIndex (7,8,9),true,(607/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[34, 55, 58, 59, 72, 24, 65],⟨areaIndex (0,7,8),true,(12893/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 45, 18, 55, 77, 76, 74],⟨areaIndex (0,1,8),true,(103291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[4, 5, 50, 57, 78, 77, 0],⟨areaIndex (0,1,7),true,(4217/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[5, 6, 51, 58, 59, 20],⟨areaIndex (2,5,7),true,(114127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[35, 16, 0, 55, 14, 50],⟨areaIndex (3,5,7),false,(681861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[36, 17, 1, 56, 58, 50, 25],⟨areaIndex (3,7,9),true,(6327/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[37, 18, 2, 57, 37],⟨areaIndex (4,5,7),false,(13489/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(13489/20000)⟩, ⟨areaIndex (3,7,9),true,(6327/62500)⟩, ⟨areaIndex (3,5,7),false,(681861/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(114127/1000000)⟩, ⟨areaIndex (0,1,7),true,(4217/40000)⟩, ⟨areaIndex (0,1,8),true,(103291/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(12893/125000)⟩, ⟨areaIndex (7,8,9),true,(607/6250)⟩, ⟨areaIndex (2,4,8),false,(5909/10000)⟩,
   ⟨areaIndex (2,3,8),false,(331367/500000)⟩, ⟨areaIndex (3,7,8),true,(30193/250000)⟩, ⟨areaIndex (3,8,9),true,(110131/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[38, 26, 24, 57, 15, 16],⟨areaIndex (3,4,8),false,(132297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[9, 50, 56, 59, 78, 32],⟨areaIndex (0,2,7),true,(135777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 51, 57, 60, 61, 26],⟨areaIndex (2,5,7),true,(128001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[11, 52, 58, 61, 18, 2],⟨areaIndex (3,4,7),false,(251323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 52, 14, 55, 86, 84, 8],⟨areaIndex (0,1,8),true,(105367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 53, 54, 31, 21, 1],⟨areaIndex (3,4,8),false,(51097/200000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 61],⟨areaIndex (0,2,4),true,(351497/500000)⟩⟩, .regular ⟨.polynomial 0,[52, 5, 65],⟨areaIndex (0,4,7),false,(408/625)⟩⟩,
   .regular ⟨.polynomial 20,[6, 76, 62],⟨areaIndex (0,2,9),true,(321777/1000000)⟩⟩, .regular ⟨.polynomial 21,[81, 79, 21],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 65, 20],⟨areaIndex (2,3,8),true,(76693/250000)⟩⟩, .regular ⟨.polynomial 23,[49, 69, 8],⟨areaIndex (4,5,7),false,(20643/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(20643/31250)⟩, ⟨areaIndex (2,3,8),true,(76693/250000)⟩, ⟨areaIndex (0,3,4),true,(144793/500000)⟩,
   ⟨areaIndex (0,2,9),true,(321777/1000000)⟩, ⟨areaIndex (0,4,7),false,(408/625)⟩, ⟨areaIndex (0,2,4),true,(351497/500000)⟩,
   ⟨areaIndex (3,4,8),false,(51097/200000)⟩, ⟨areaIndex (0,1,8),true,(105367/1000000)⟩, ⟨areaIndex (3,4,7),false,(251323/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(128001/1000000)⟩, ⟨areaIndex (0,2,7),true,(135777/1000000)⟩, ⟨areaIndex (3,4,8),false,(132297/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[67, 66, 19],⟨areaIndex (2,8,9),true,(3539/12500)⟩⟩, .regular ⟨.polynomial 25,[6, 73, 4, 77, 59],⟨areaIndex (2,4,9),true,(11619/100000)⟩⟩,
   .regular ⟨.polynomial 6,[92, 66, 4, 74, 29],⟨areaIndex (0,3,9),true,(208973/1000000)⟩⟩, .regular ⟨.polynomial 7,[78, 67, 75, 68, 30],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 68, 6, 2, 31],⟨areaIndex (0,4,9),true,(80903/250000)⟩⟩, .regular ⟨.polynomial 27,[97, 80, 90, 35, 57],⟨areaIndex (0,2,5),true,(35949/250000)⟩⟩,
   .regular ⟨.polynomial 9,[90, 75, 88, 7, 12],⟨areaIndex (0,2,8),true,(53307/250000)⟩⟩, .regular ⟨.polynomial 9,[91, 76, 89, 8, 53],⟨areaIndex (3,4,8),true,(21381/200000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 90, 68, 13, 75, 91, 12],⟨areaIndex (2,5,8),true,(26327/200000)⟩⟩, .regular ⟨.polynomial 28,[73, 2, 7, 93, 81, 91, 36],⟨areaIndex (0,8,9),true,(128381/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[80, 0, 77, 5, 79, 90, 66],⟨areaIndex (4,7,8),true,(97957/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 78, 93, 85, 95, 81, 17],⟨areaIndex (0,2,7),true,(173119/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(173119/1000000)⟩, ⟨areaIndex (4,7,8),true,(97957/1000000)⟩, ⟨areaIndex (0,8,9),true,(128381/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(26327/200000)⟩, ⟨areaIndex (3,4,8),true,(21381/200000)⟩, ⟨areaIndex (0,2,8),true,(53307/250000)⟩,
   ⟨areaIndex (0,2,5),true,(35949/250000)⟩, ⟨areaIndex (0,4,9),true,(80903/250000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩,
   ⟨areaIndex (0,3,9),true,(208973/1000000)⟩, ⟨areaIndex (2,4,9),true,(11619/100000)⟩, ⟨areaIndex (2,8,9),true,(3539/12500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[88, 92, 14, 78, 17, 25, 70],⟨areaIndex (4,7,9),true,(61253/500000)⟩⟩, .regular ⟨.polynomial 31,[70, 1, 83],⟨areaIndex (0,4,7),false,(307729/500000)⟩⟩,
   .regular ⟨.polynomial 32,[71, 7, 96],⟨areaIndex (2,4,8),false,(575349/1000000)⟩⟩, .regular ⟨.polynomial 13,[99, 97, 7],⟨areaIndex (0,3,4),true,(58581/200000)⟩⟩,
   .regular ⟨.polynomial 14,[98, 34, 5],⟨areaIndex (0,4,7),true,(294101/1000000)⟩⟩, .regular ⟨.polynomial 33,[87, 84, 6],⟨areaIndex (2,4,8),true,(283957/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[56, 7, 78],⟨areaIndex (4,5,7),true,(293601/1000000)⟩⟩, .support 34 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 4] ⟨areaIndex (2,4,9),true,(123889/1000000)⟩,
   .support 35 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [2, 45] ⟨areaIndex (4,8,9),true,(7861/62500)⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[78, 91, 4, 9, 18, 93, 85],⟨areaIndex (3,7,9),true,(52617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[79, 4, 104, 15, 79],⟨areaIndex (0,2,8),false,(25231/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[80, 5, 105, 16, 79, 72],⟨areaIndex (2,8,9),false,(556433/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(556433/1000000)⟩, ⟨areaIndex (0,2,8),false,(25231/50000)⟩, ⟨areaIndex (3,7,9),true,(52617/500000)⟩,
   ⟨areaIndex (4,8,9),true,(7861/62500)⟩, ⟨areaIndex (2,4,9),true,(123889/1000000)⟩, ⟨areaIndex (4,5,7),true,(293601/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(283957/1000000)⟩, ⟨areaIndex (0,4,7),true,(294101/1000000)⟩, ⟨areaIndex (0,3,4),true,(58581/200000)⟩,
   ⟨areaIndex (2,4,8),false,(575349/1000000)⟩, ⟨areaIndex (0,4,7),false,(307729/500000)⟩, ⟨areaIndex (4,7,9),true,(61253/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[81, 6, 106, 17, 21, 96, 88],⟨areaIndex (3,8,9),true,(26071/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[82, 7, 107, 18, 108, 96],⟨areaIndex (4,5,8),true,(103167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[82, 92, 106, 14, 110, 27, 1],⟨areaIndex (3,7,8),true,(32741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[82, 19, 109, 111, 107, 5, 14],⟨areaIndex (7,8,9),true,(12431/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[81, 102, 105, 106, 35, 21, 112],⟨areaIndex (0,7,8),true,(6923/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[79, 10, 38, 99, 58, 94],⟨areaIndex (3,5,7),false,(666123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[80, 11, 39, 100, 102, 94, 26],⟨areaIndex (3,7,9),true,(108421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[81, 5, 22, 13, 103, 95, 27],⟨areaIndex (3,8,9),true,(70043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[17, 21, 99, 102, 127, 125, 39],⟨areaIndex (0,1,7),true,(106087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[18, 22, 100, 103, 60, 39],⟨areaIndex (3,4,7),false,(248373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 94, 7, 97, 128, 126, 1],⟨areaIndex (0,1,8),true,(13219/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[35, 95, 24, 9, 40, 29, 23],⟨areaIndex (0,2,8),true,(113551/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(113551/500000)⟩, ⟨areaIndex (0,1,8),true,(13219/125000)⟩, ⟨areaIndex (3,4,7),false,(248373/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(106087/1000000)⟩, ⟨areaIndex (3,8,9),true,(70043/500000)⟩, ⟨areaIndex (3,7,9),true,(108421/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(666123/1000000)⟩, ⟨areaIndex (0,7,8),true,(6923/62500)⟩, ⟨areaIndex (7,8,9),true,(12431/125000)⟩,
   ⟨areaIndex (3,7,8),true,(32741/250000)⟩, ⟨areaIndex (4,5,8),true,(103167/1000000)⟩, ⟨areaIndex (3,8,9),true,(26071/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[36, 96, 25, 10, 64, 2],⟨areaIndex (3,4,8),false,(1587/6250)⟩⟩, .regular ⟨.polynomial 19,[8, 104],⟨areaIndex (0,2,4),true,(355309/500000)⟩⟩,
   .regular ⟨.polynomial 1,[95, 2, 120],⟨areaIndex (2,4,8),false,(22459/40000)⟩⟩, .regular ⟨.polynomial 36,[121, 29, 18],⟨areaIndex (0,4,9),true,(347157/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[114, 107, 13],⟨areaIndex (2,3,8),true,(79241/250000)⟩⟩, .regular ⟨.polynomial 24,[108, 107, 13],⟨areaIndex (2,8,9),true,(35681/125000)⟩⟩,
   .regular ⟨.polynomial 5,[113, 109, 112, 33, 3],⟨areaIndex (2,5,7),true,(68377/500000)⟩⟩, .regular ⟨.polynomial 9,[127, 25, 125, 2, 20],⟨areaIndex (3,4,8),true,(110747/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 126, 104, 6, 111, 127, 30],⟨areaIndex (2,5,8),true,(8881/62500)⟩⟩, .regular ⟨.polynomial 28,[109, 9, 25, 129, 117, 127, 72],⟨areaIndex (0,8,9),true,(67469/500000)⟩⟩,
   .regular ⟨.polynomial 29,[116, 0, 113, 6, 28, 126, 102],⟨areaIndex (4,7,8),true,(20531/200000)⟩⟩, .regular ⟨.polynomial 30,[31, 114, 129, 121, 131, 117, 10],⟨areaIndex (0,2,7),true,(87701/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(87701/500000)⟩, ⟨areaIndex (4,7,8),true,(20531/200000)⟩, ⟨areaIndex (0,8,9),true,(67469/500000)⟩,
   ⟨areaIndex (2,5,8),true,(8881/62500)⟩, ⟨areaIndex (3,4,8),true,(110747/1000000)⟩, ⟨areaIndex (2,5,7),true,(68377/500000)⟩,
   ⟨areaIndex (2,8,9),true,(35681/125000)⟩, ⟨areaIndex (2,3,8),true,(79241/250000)⟩, ⟨areaIndex (0,4,9),true,(347157/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(22459/40000)⟩, ⟨areaIndex (0,2,4),true,(355309/500000)⟩, ⟨areaIndex (3,4,8),false,(1587/6250)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[124, 128, 32, 114, 10, 17, 106],⟨areaIndex (4,7,9),true,(25891/200000)⟩⟩, .regular ⟨.polynomial 31,[106, 1, 119],⟨areaIndex (0,4,7),false,(24527/40000)⟩⟩,
   .regular ⟨.polynomial 13,[134, 132, 6],⟨areaIndex (0,3,4),true,(296747/1000000)⟩⟩, .regular ⟨.polynomial 37,[101, 121, 8],⟨areaIndex (4,5,7),false,(651823/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[122, 119, 5],⟨areaIndex (2,4,8),true,(57731/200000)⟩⟩, .regular ⟨.polynomial 15,[27, 6, 113],⟨areaIndex (4,5,7),true,(149411/500000)⟩⟩,
   .support 34 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [12, 15] ⟨areaIndex (2,4,9),true,(128779/1000000)⟩, .support 35 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [2, 31] ⟨areaIndex (4,8,9),true,(2057/15625)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[113, 3, 138, 20, 113],⟨areaIndex (0,2,8),false,(249961/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[114, 4, 139, 21, 140, 128],⟨areaIndex (4,5,8),true,(51831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[114, 124, 138, 10, 142, 17, 26],⟨areaIndex (3,7,8),true,(134913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[114, 15, 141, 143, 139, 28, 10],⟨areaIndex (7,8,9),true,(50507/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(50507/500000)⟩, ⟨areaIndex (3,7,8),true,(134913/1000000)⟩, ⟨areaIndex (4,5,8),true,(51831/500000)⟩,
   ⟨areaIndex (0,2,8),false,(249961/500000)⟩, ⟨areaIndex (4,8,9),true,(2057/15625)⟩, ⟨areaIndex (2,4,9),true,(128779/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(149411/500000)⟩, ⟨areaIndex (2,4,8),true,(57731/200000)⟩, ⟨areaIndex (4,5,7),false,(651823/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(296747/1000000)⟩, ⟨areaIndex (0,4,7),false,(24527/40000)⟩, ⟨areaIndex (4,7,9),true,(25891/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[113, 134, 137, 138, 25, 24, 144],⟨areaIndex (0,7,8),true,(112679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[111, 7, 18, 131, 90, 126],⟨areaIndex (3,5,7),false,(328097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[112, 4, 17, 9, 134, 126, 58],⟨areaIndex (3,8,9),true,(28173/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[24, 16, 130, 133, 158, 156, 28],⟨areaIndex (0,1,7),true,(53237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[25, 17, 131, 134, 91, 27],⟨areaIndex (3,4,7),false,(24669/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 125, 6, 128, 159, 157, 1],⟨areaIndex (0,1,8),true,(105999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[14, 126, 19, 8, 28, 60, 18],⟨areaIndex (0,2,8),true,(114847/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[15, 127, 20, 9, 95, 2],⟨areaIndex (3,4,8),false,(252909/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 135],⟨areaIndex (0,2,4),true,(712529/1000000)⟩⟩, .regular ⟨.polynomial 1,[126, 2, 151],⟨areaIndex (2,4,8),false,(558883/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[152, 24, 14],⟨areaIndex (0,4,9),true,(179793/500000)⟩⟩, .regular ⟨.polynomial 22,[145, 138, 12],⟨areaIndex (2,3,8),true,(320913/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(320913/1000000)⟩, ⟨areaIndex (0,4,9),true,(179793/500000)⟩, ⟨areaIndex (2,4,8),false,(558883/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(712529/1000000)⟩, ⟨areaIndex (3,4,8),false,(252909/1000000)⟩, ⟨areaIndex (0,2,8),true,(114847/500000)⟩,
   ⟨areaIndex (0,1,8),true,(105999/1000000)⟩, ⟨areaIndex (3,4,7),false,(24669/100000)⟩, ⟨areaIndex (0,1,7),true,(53237/500000)⟩,
   ⟨areaIndex (3,8,9),true,(28173/200000)⟩, ⟨areaIndex (3,5,7),false,(328097/500000)⟩, ⟨areaIndex (0,7,8),true,(112679/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[139, 138, 12],⟨areaIndex (2,8,9),true,(143507/500000)⟩⟩, .regular ⟨.polynomial 5,[144, 140, 143, 28, 3],⟨areaIndex (2,5,7),true,(139129/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 138, 23, 19, 128],⟨areaIndex (2,3,4),true,(29677/250000)⟩⟩, .regular ⟨.polynomial 38,[22, 139, 20, 31, 102],⟨areaIndex (4,8,9),true,(26867/200000)⟩⟩,
   .regular ⟨.polynomial 9,[160, 23, 158, 4, 19],⟨areaIndex (3,4,8),true,(113397/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 159, 137, 8, 144, 160, 27],⟨areaIndex (2,5,8),true,(5731/40000)⟩⟩,
   .regular ⟨.polynomial 28,[142, 11, 23, 162, 150, 160, 105],⟨areaIndex (0,8,9),true,(34303/250000)⟩⟩, .regular ⟨.polynomial 29,[149, 0, 146, 8, 26, 159, 135],⟨areaIndex (4,7,8),true,(21051/200000)⟩⟩,
   .regular ⟨.polynomial 30,[29, 147, 162, 154, 164, 150, 12],⟨areaIndex (0,2,7),true,(44379/250000)⟩⟩, .regular ⟨.polynomial 12,[6, 161, 30, 147, 12, 50, 139],⟨areaIndex (4,7,9),true,(130119/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[139, 1, 152],⟨areaIndex (0,4,7),false,(611061/1000000)⟩⟩, .regular ⟨.polynomial 13,[167, 165, 6],⟨areaIndex (0,3,4),true,(299397/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(299397/1000000)⟩, ⟨areaIndex (0,4,7),false,(611061/1000000)⟩, ⟨areaIndex (4,7,9),true,(130119/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(44379/250000)⟩, ⟨areaIndex (4,7,8),true,(21051/200000)⟩, ⟨areaIndex (0,8,9),true,(34303/250000)⟩,
   ⟨areaIndex (2,5,8),true,(5731/40000)⟩, ⟨areaIndex (3,4,8),true,(113397/1000000)⟩, ⟨areaIndex (4,8,9),true,(26867/200000)⟩,
   ⟨areaIndex (2,3,4),true,(29677/250000)⟩, ⟨areaIndex (2,5,7),true,(139129/1000000)⟩, ⟨areaIndex (2,8,9),true,(143507/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[166, 5, 8],⟨areaIndex (0,4,9),true,(364547/1000000)⟩⟩, .regular ⟨.polynomial 33,[155, 152, 5],⟨areaIndex (2,4,8),true,(58251/200000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 6, 146],⟨areaIndex (4,5,7),true,(301917/1000000)⟩⟩, .support 34 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [14, 17] ⟨areaIndex (2,4,9),true,(130213/1000000)⟩,
   .regular ⟨.polynomial 18,[13],⟨areaIndex (2,4,5),false,(220323/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[146, 3, 171, 22, 146],⟨areaIndex (0,2,8),false,(248661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[147, 4, 172, 23, 173, 161],⟨areaIndex (4,5,8),true,(103937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[147, 157, 171, 10, 175, 19, 28],⟨areaIndex (3,7,8),true,(16973/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[147, 15, 174, 176, 172, 61, 10],⟨areaIndex (7,8,9),true,(25279/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[146, 167, 170, 171, 27, 26, 177],⟨areaIndex (0,7,8),true,(113059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 7, 20, 164, 123, 159],⟨areaIndex (3,5,7),false,(326709/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 8, 21, 165, 167, 159, 91],⟨areaIndex (3,7,9),true,(54213/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(54213/500000)⟩, ⟨areaIndex (3,5,7),false,(326709/500000)⟩, ⟨areaIndex (0,7,8),true,(113059/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(25279/250000)⟩, ⟨areaIndex (3,7,8),true,(16973/125000)⟩, ⟨areaIndex (4,5,8),true,(103937/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(248661/500000)⟩, ⟨areaIndex (2,4,5),false,(220323/250000)⟩, ⟨areaIndex (2,4,9),true,(130213/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(301917/1000000)⟩, ⟨areaIndex (2,4,8),true,(58251/200000)⟩, ⟨areaIndex (0,4,9),true,(364547/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 9, 22, 166, 7],⟨areaIndex (4,5,7),false,(649163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 6, 19, 11, 169, 161, 93],⟨areaIndex (3,8,9),true,(2208/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[28, 18, 165, 168, 193, 191, 32],⟨areaIndex (0,1,7),true,(106577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[29, 19, 166, 169, 126, 31],⟨areaIndex (3,4,7),false,(246247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 160, 8, 163, 194, 192, 1],⟨areaIndex (0,1,8),true,(106069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 161, 21, 10, 32, 95, 20],⟨areaIndex (0,2,8),true,(14417/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 162, 22, 11, 130, 2],⟨areaIndex (3,4,8),false,(63149/250000)⟩⟩, .regular ⟨.polynomial 19,[9, 170],⟨areaIndex (0,2,4),true,(712909/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[161, 2, 186],⟨areaIndex (2,4,8),false,(111581/200000)⟩⟩, .regular ⟨.polynomial 22,[179, 172, 13],⟨areaIndex (2,3,8),true,(40223/125000)⟩⟩,
   .regular ⟨.polynomial 24,[173, 172, 13],⟨areaIndex (2,8,9),true,(71779/250000)⟩⟩, .regular ⟨.polynomial 5,[178, 174, 177, 29, 2],⟨areaIndex (2,5,7),true,(139569/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(139569/1000000)⟩, ⟨areaIndex (2,8,9),true,(71779/250000)⟩, ⟨areaIndex (2,3,8),true,(40223/125000)⟩,
   ⟨areaIndex (2,4,8),false,(111581/200000)⟩, ⟨areaIndex (0,2,4),true,(712909/1000000)⟩, ⟨areaIndex (3,4,8),false,(63149/250000)⟩,
   ⟨areaIndex (0,2,8),true,(14417/62500)⟩, ⟨areaIndex (0,1,8),true,(106069/1000000)⟩, ⟨areaIndex (3,4,7),false,(246247/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(106577/1000000)⟩, ⟨areaIndex (3,8,9),true,(2208/15625)⟩, ⟨areaIndex (4,5,7),false,(649163/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[4, 172, 24, 20, 162],⟨areaIndex (2,3,4),true,(14953/125000)⟩⟩, .regular ⟨.polynomial 38,[23, 173, 21, 32, 136],⟨areaIndex (4,8,9),true,(34193/250000)⟩⟩,
   .regular ⟨.polynomial 9,[194, 24, 192, 4, 20],⟨areaIndex (3,4,8),true,(114639/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 193, 171, 7, 178, 194, 28],⟨areaIndex (2,5,8),true,(17987/125000)⟩⟩,
   .regular ⟨.polynomial 28,[176, 10, 24, 196, 184, 194, 139],⟨areaIndex (0,8,9),true,(27589/200000)⟩⟩, .regular ⟨.polynomial 29,[183, 0, 180, 28, 27, 193, 169],⟨areaIndex (4,7,8),true,(53183/500000)⟩⟩,
   .regular ⟨.polynomial 30,[30, 181, 196, 188, 198, 184, 11],⟨areaIndex (0,2,7),true,(178711/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 195, 31, 181, 11, 19, 173],⟨areaIndex (4,7,9),true,(65271/500000)⟩⟩,
   .regular ⟨.polynomial 40,[173, 32, 143],⟨areaIndex (0,2,3),false,(44409/50000)⟩⟩, .regular ⟨.polynomial 31,[174, 2, 187],⟨areaIndex (0,4,7),false,(304933/500000)⟩⟩,
   .regular ⟨.polynomial 13,[202, 200, 7],⟨areaIndex (0,3,4),true,(300639/1000000)⟩⟩, .regular ⟨.polynomial 39,[201, 6, 9],⟨areaIndex (0,4,9),true,(367717/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(367717/1000000)⟩, ⟨areaIndex (0,3,4),true,(300639/1000000)⟩, ⟨areaIndex (0,4,7),false,(304933/500000)⟩,
   ⟨areaIndex (0,2,3),false,(44409/50000)⟩, ⟨areaIndex (4,7,9),true,(65271/500000)⟩, ⟨areaIndex (0,2,7),true,(178711/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(53183/500000)⟩, ⟨areaIndex (0,8,9),true,(27589/200000)⟩, ⟨areaIndex (2,5,8),true,(17987/125000)⟩,
   ⟨areaIndex (3,4,8),true,(114639/1000000)⟩, ⟨areaIndex (4,8,9),true,(34193/250000)⟩, ⟨areaIndex (2,3,4),true,(14953/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[190, 187, 6],⟨areaIndex (2,4,8),true,(146183/500000)⟩⟩, .regular ⟨.polynomial 15,[30, 7, 181],⟨areaIndex (4,5,7),true,(303303/1000000)⟩⟩,
   .support 34 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [15, 17] ⟨areaIndex (2,4,9),true,(130533/1000000)⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (2,4,5),false,(110047/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[181, 3, 206, 22, 181],⟨areaIndex (0,2,8),false,(496211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[182, 4, 207, 23, 208, 196],⟨areaIndex (4,5,8),true,(52027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[182, 192, 206, 11, 210, 20, 28],⟨areaIndex (3,7,8),true,(136099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[182, 16, 209, 211, 207, 31, 11],⟨areaIndex (7,8,9),true,(50591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[181, 202, 205, 206, 27, 26, 212],⟨areaIndex (0,7,8),true,(283/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 7, 21, 199, 158, 194],⟨areaIndex (3,5,7),false,(130531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 8, 22, 200, 202, 194, 126],⟨areaIndex (3,7,9),true,(54221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 9, 23, 201, 7],⟨areaIndex (4,5,7),false,(647807/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(647807/1000000)⟩, ⟨areaIndex (3,7,9),true,(54221/500000)⟩, ⟨areaIndex (3,5,7),false,(130531/200000)⟩,
   ⟨areaIndex (0,7,8),true,(283/2500)⟩, ⟨areaIndex (7,8,9),true,(50591/500000)⟩, ⟨areaIndex (3,7,8),true,(136099/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(52027/500000)⟩, ⟨areaIndex (0,2,8),false,(496211/1000000)⟩, ⟨areaIndex (2,4,5),false,(110047/125000)⟩,
   ⟨areaIndex (2,4,9),true,(130533/1000000)⟩, ⟨areaIndex (4,5,7),true,(303303/1000000)⟩, ⟨areaIndex (2,4,8),true,(146183/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 6, 20, 11, 204, 196, 128],⟨areaIndex (3,8,9),true,(141547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[28, 19, 200, 203, 228, 226, 32],⟨areaIndex (0,1,7),true,(106613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[29, 20, 201, 204, 161, 31],⟨areaIndex (3,4,7),false,(24609/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 195, 8, 198, 229, 227, 1],⟨areaIndex (0,1,8),true,(10609/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 196, 22, 10, 32, 130, 21],⟨areaIndex (0,2,8),true,(115553/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 197, 23, 11, 165, 2],⟨areaIndex (3,4,8),false,(7889/31250)⟩⟩,
   .regular ⟨.polynomial 19,[9, 205],⟨areaIndex (0,2,4),true,(14261/20000)⟩⟩, .regular ⟨.polynomial 1,[196, 2, 221],⟨areaIndex (2,4,8),false,(557471/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[214, 207, 13],⟨areaIndex (2,3,8),true,(322099/1000000)⟩⟩, .regular ⟨.polynomial 24,[208, 207, 13],⟨areaIndex (2,8,9),true,(143591/500000)⟩⟩,
   .regular ⟨.polynomial 5,[213, 209, 212, 30, 2],⟨areaIndex (2,5,7),true,(139781/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 207, 24, 20, 197],⟨areaIndex (2,3,4),true,(29983/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(29983/250000)⟩, ⟨areaIndex (2,5,7),true,(139781/1000000)⟩, ⟨areaIndex (2,8,9),true,(143591/500000)⟩,
   ⟨areaIndex (2,3,8),true,(322099/1000000)⟩, ⟨areaIndex (2,4,8),false,(557471/1000000)⟩, ⟨areaIndex (0,2,4),true,(14261/20000)⟩,
   ⟨areaIndex (3,4,8),false,(7889/31250)⟩, ⟨areaIndex (0,2,8),true,(115553/500000)⟩, ⟨areaIndex (0,1,8),true,(10609/100000)⟩,
   ⟨areaIndex (3,4,7),false,(24609/100000)⟩, ⟨areaIndex (0,1,7),true,(106613/1000000)⟩, ⟨areaIndex (3,8,9),true,(141547/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[23, 208, 21, 33, 171],⟨areaIndex (4,8,9),true,(68879/500000)⟩⟩, .regular ⟨.polynomial 9,[229, 24, 227, 4, 20],⟨areaIndex (3,4,8),true,(115163/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 228, 206, 7, 213, 229, 28],⟨areaIndex (2,5,8),true,(18029/125000)⟩⟩, .regular ⟨.polynomial 28,[211, 10, 24, 231, 219, 229, 174],⟨areaIndex (0,8,9),true,(69087/500000)⟩⟩,
   .regular ⟨.polynomial 29,[218, 0, 215, 28, 27, 228, 204],⟨areaIndex (4,7,8),true,(106971/1000000)⟩⟩, .regular ⟨.polynomial 30,[30, 216, 231, 223, 233, 219, 11],⟨areaIndex (0,2,7),true,(89637/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 230, 31, 216, 11, 19, 33],⟨areaIndex (4,7,9),true,(16387/125000)⟩⟩, .regular ⟨.polynomial 40,[208, 32, 178],⟨areaIndex (0,2,3),false,(443469/500000)⟩⟩,
   .regular ⟨.polynomial 31,[209, 2, 222],⟨areaIndex (0,4,7),false,(609303/1000000)⟩⟩, .regular ⟨.polynomial 13,[237, 235, 7],⟨areaIndex (0,3,4),true,(301163/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[236, 6, 9],⟨areaIndex (0,4,9),true,(92233/250000)⟩⟩, .regular ⟨.polynomial 33,[225, 222, 6],⟨areaIndex (2,4,8),true,(292971/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(292971/1000000)⟩, ⟨areaIndex (0,4,9),true,(92233/250000)⟩, ⟨areaIndex (0,3,4),true,(301163/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(609303/1000000)⟩, ⟨areaIndex (0,2,3),false,(443469/500000)⟩, ⟨areaIndex (4,7,9),true,(16387/125000)⟩,
   ⟨areaIndex (0,2,7),true,(89637/500000)⟩, ⟨areaIndex (4,7,8),true,(106971/1000000)⟩, ⟨areaIndex (0,8,9),true,(69087/500000)⟩,
   ⟨areaIndex (2,5,8),true,(18029/125000)⟩, ⟨areaIndex (3,4,8),true,(115163/1000000)⟩, ⟨areaIndex (4,8,9),true,(68879/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[30, 7, 216],⟨areaIndex (4,5,7),true,(12161/40000)⟩⟩, .support 34 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [15, 17] ⟨areaIndex (2,4,9),true,(26137/200000)⟩,
   .regular ⟨.polynomial 18,[14],⟨areaIndex (2,4,5),false,(220017/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[216, 3, 241, 22, 216],⟨areaIndex (0,2,8),false,(247803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[217, 4, 242, 23, 243, 231],⟨areaIndex (4,5,8),true,(52059/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[217, 227, 241, 11, 245, 20, 28],⟨areaIndex (3,7,8),true,(136241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[217, 16, 244, 246, 242, 31, 11],⟨areaIndex (7,8,9),true,(10127/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[216, 237, 240, 241, 27, 26, 247],⟨areaIndex (0,7,8),true,(113261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 7, 21, 234, 193, 229],⟨areaIndex (3,5,7),false,(26093/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 8, 22, 235, 237, 229, 161],⟨areaIndex (3,7,9),true,(3389/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 9, 23, 236, 7],⟨areaIndex (4,5,7),false,(647287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 6, 20, 11, 239, 231, 163],⟨areaIndex (3,8,9),true,(4427/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(4427/31250)⟩, ⟨areaIndex (4,5,7),false,(647287/1000000)⟩, ⟨areaIndex (3,7,9),true,(3389/31250)⟩,
   ⟨areaIndex (3,5,7),false,(26093/40000)⟩, ⟨areaIndex (0,7,8),true,(113261/1000000)⟩, ⟨areaIndex (7,8,9),true,(10127/100000)⟩,
   ⟨areaIndex (3,7,8),true,(136241/1000000)⟩, ⟨areaIndex (4,5,8),true,(52059/500000)⟩, ⟨areaIndex (0,2,8),false,(247803/500000)⟩,
   ⟨areaIndex (2,4,5),false,(220017/250000)⟩, ⟨areaIndex (2,4,9),true,(26137/200000)⟩, ⟨areaIndex (4,5,7),true,(12161/40000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[28, 19, 235, 238, 263, 261, 32],⟨areaIndex (0,1,7),true,(106627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[29, 20, 236, 239, 196, 31],⟨areaIndex (3,4,7),false,(123009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 230, 8, 233, 264, 262, 1],⟨areaIndex (0,1,8),true,(53049/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 231, 22, 10, 32, 165, 21],⟨areaIndex (0,2,8),true,(231291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 232, 23, 11, 200, 2],⟨areaIndex (3,4,8),false,(252387/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 240],⟨areaIndex (0,2,4),true,(713111/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[231, 2, 256],⟨areaIndex (2,4,8),false,(278643/500000)⟩⟩, .regular ⟨.polynomial 22,[249, 242, 13],⟨areaIndex (2,3,8),true,(322241/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[243, 242, 13],⟨areaIndex (2,8,9),true,(28727/100000)⟩⟩, .regular ⟨.polynomial 5,[248, 244, 247, 30, 2],⟨areaIndex (2,5,7),true,(34971/250000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 242, 24, 20, 232],⟨areaIndex (2,3,4),true,(30017/250000)⟩⟩, .regular ⟨.polynomial 38,[23, 243, 21, 33, 206],⟨areaIndex (4,8,9),true,(138223/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(138223/1000000)⟩, ⟨areaIndex (2,3,4),true,(30017/250000)⟩, ⟨areaIndex (2,5,7),true,(34971/250000)⟩,
   ⟨areaIndex (2,8,9),true,(28727/100000)⟩, ⟨areaIndex (2,3,8),true,(322241/1000000)⟩, ⟨areaIndex (2,4,8),false,(278643/500000)⟩,
   ⟨areaIndex (0,2,4),true,(713111/1000000)⟩, ⟨areaIndex (3,4,8),false,(252387/1000000)⟩, ⟨areaIndex (0,2,8),true,(231291/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(53049/500000)⟩, ⟨areaIndex (3,4,7),false,(123009/500000)⟩, ⟨areaIndex (0,1,7),true,(106627/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 9,[264, 24, 262, 4, 20],⟨areaIndex (3,4,8),true,(115443/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 263, 241, 7, 248, 264, 28],⟨areaIndex (2,5,8),true,(14439/100000)⟩⟩,
   .regular ⟨.polynomial 28,[246, 10, 24, 266, 254, 264, 209],⟨areaIndex (0,8,9),true,(138277/1000000)⟩⟩, .regular ⟨.polynomial 29,[253, 0, 250, 28, 27, 263, 239],⟨areaIndex (4,7,8),true,(26807/250000)⟩⟩,
   .regular ⟨.polynomial 30,[30, 251, 266, 258, 268, 254, 11],⟨areaIndex (0,2,7),true,(17951/100000)⟩⟩, .regular ⟨.polynomial 12,[6, 265, 31, 251, 11, 19, 33],⟨areaIndex (4,7,9),true,(131361/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[243, 32, 213],⟨areaIndex (0,2,3),false,(443207/500000)⟩⟩, .regular ⟨.polynomial 31,[244, 2, 257],⟨areaIndex (0,4,7),false,(609067/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[272, 270, 7],⟨areaIndex (0,3,4),true,(301443/1000000)⟩⟩, .regular ⟨.polynomial 39,[271, 6, 9],⟨areaIndex (0,4,9),true,(739/2000)⟩⟩,
   .regular ⟨.polynomial 33,[260, 257, 6],⟨areaIndex (2,4,8),true,(73307/250000)⟩⟩, .regular ⟨.polynomial 15,[30, 7, 251],⟨areaIndex (4,5,7),true,(152173/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(152173/500000)⟩, ⟨areaIndex (2,4,8),true,(73307/250000)⟩, ⟨areaIndex (0,4,9),true,(739/2000)⟩,
   ⟨areaIndex (0,3,4),true,(301443/1000000)⟩, ⟨areaIndex (0,4,7),false,(609067/1000000)⟩, ⟨areaIndex (0,2,3),false,(443207/500000)⟩,
   ⟨areaIndex (4,7,9),true,(131361/1000000)⟩, ⟨areaIndex (0,2,7),true,(17951/100000)⟩, ⟨areaIndex (4,7,8),true,(26807/250000)⟩,
   ⟨areaIndex (0,8,9),true,(138277/1000000)⟩, ⟨areaIndex (2,5,8),true,(14439/100000)⟩, ⟨areaIndex (3,4,8),true,(115443/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.support 34 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [15, 17] ⟨areaIndex (2,4,9),true,(130777/1000000)⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (2,4,5),false,(219983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[251, 3, 276, 22, 251],⟨areaIndex (0,2,8),false,(495349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[252, 4, 277, 23, 278, 266],⟨areaIndex (4,5,8),true,(20829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[252, 262, 276, 11, 280, 20, 28],⟨areaIndex (3,7,8),true,(136307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[252, 16, 279, 281, 277, 31, 11],⟨areaIndex (7,8,9),true,(1583/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[251, 272, 275, 276, 27, 26, 282],⟨areaIndex (0,7,8),true,(56643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 7, 21, 269, 228, 264],⟨areaIndex (3,5,7),false,(81521/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 8, 22, 270, 272, 264, 196],⟨areaIndex (3,7,9),true,(2169/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 9, 23, 271, 7],⟨areaIndex (4,5,7),false,(80881/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 6, 20, 11, 274, 266, 198],⟨areaIndex (3,8,9),true,(70857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[28, 19, 270, 273, 298, 296, 32],⟨areaIndex (0,1,7),true,(106633/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(106633/1000000)⟩, ⟨areaIndex (3,8,9),true,(70857/500000)⟩, ⟨areaIndex (4,5,7),false,(80881/125000)⟩,
   ⟨areaIndex (3,7,9),true,(2169/20000)⟩, ⟨areaIndex (3,5,7),false,(81521/125000)⟩, ⟨areaIndex (0,7,8),true,(56643/500000)⟩,
   ⟨areaIndex (7,8,9),true,(1583/15625)⟩, ⟨areaIndex (3,7,8),true,(136307/1000000)⟩, ⟨areaIndex (4,5,8),true,(20829/200000)⟩,
   ⟨areaIndex (0,2,8),false,(495349/1000000)⟩, ⟨areaIndex (2,4,5),false,(219983/250000)⟩, ⟨areaIndex (2,4,9),true,(130777/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[29, 20, 271, 274, 231, 31],⟨areaIndex (3,4,7),false,(61497/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 265, 8, 268, 299, 297, 1],⟨areaIndex (0,1,8),true,(53051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 266, 22, 10, 32, 200, 21],⟨areaIndex (0,2,8),true,(231371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 267, 23, 11, 235, 2],⟨areaIndex (3,4,8),false,(6309/25000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 275],⟨areaIndex (0,2,4),true,(44571/62500)⟩⟩, .regular ⟨.polynomial 1,[266, 2, 291],⟨areaIndex (2,4,8),false,(278603/500000)⟩⟩,
   .regular ⟨.polynomial 22,[284, 277, 13],⟨areaIndex (2,3,8),true,(322307/1000000)⟩⟩, .regular ⟨.polynomial 24,[278, 277, 13],⟨areaIndex (2,8,9),true,(17957/62500)⟩⟩,
   .regular ⟨.polynomial 5,[283, 279, 282, 30, 2],⟨areaIndex (2,5,7),true,(13993/100000)⟩⟩, .regular ⟨.polynomial 26,[4, 277, 24, 20, 267],⟨areaIndex (2,3,4),true,(7509/62500)⟩⟩,
   .regular ⟨.polynomial 38,[23, 278, 21, 33, 241],⟨areaIndex (4,8,9),true,(27691/200000)⟩⟩, .regular ⟨.polynomial 9,[299, 24, 297, 4, 20],⟨areaIndex (3,4,8),true,(28891/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(28891/250000)⟩, ⟨areaIndex (4,8,9),true,(27691/200000)⟩, ⟨areaIndex (2,3,4),true,(7509/62500)⟩,
   ⟨areaIndex (2,5,7),true,(13993/100000)⟩, ⟨areaIndex (2,8,9),true,(17957/62500)⟩, ⟨areaIndex (2,3,8),true,(322307/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(278603/500000)⟩, ⟨areaIndex (0,2,4),true,(44571/62500)⟩, ⟨areaIndex (3,4,8),false,(6309/25000)⟩,
   ⟨areaIndex (0,2,8),true,(231371/1000000)⟩, ⟨areaIndex (0,1,8),true,(53051/500000)⟩, ⟨areaIndex (3,4,7),false,(61497/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 10,[3, 298, 276, 7, 283, 299, 28],⟨areaIndex (2,5,8),true,(144457/1000000)⟩⟩, .regular ⟨.polynomial 28,[281, 10, 24, 301, 289, 299, 244],⟨areaIndex (0,8,9),true,(138329/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[288, 0, 285, 28, 27, 298, 274],⟨areaIndex (4,7,8),true,(53673/500000)⟩⟩, .regular ⟨.polynomial 30,[30, 286, 301, 293, 303, 289, 11],⟨areaIndex (0,2,7),true,(179633/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 300, 31, 286, 11, 19, 33],⟨areaIndex (4,7,9),true,(131481/1000000)⟩⟩, .regular ⟨.polynomial 40,[278, 32, 248],⟨areaIndex (0,2,3),false,(443067/500000)⟩⟩,
   .regular ⟨.polynomial 31,[279, 2, 292],⟨areaIndex (0,4,7),false,(38059/62500)⟩⟩, .regular ⟨.polynomial 13,[307, 305, 7],⟨areaIndex (0,3,4),true,(75391/250000)⟩⟩,
   .regular ⟨.polynomial 39,[306, 6, 9],⟨areaIndex (0,4,9),true,(46223/125000)⟩⟩, .regular ⟨.polynomial 33,[295, 292, 6],⟨areaIndex (2,4,8),true,(146673/500000)⟩⟩,
   .regular ⟨.polynomial 15,[30, 7, 286],⟨areaIndex (4,5,7),true,(304491/1000000)⟩⟩, .support 34 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [15, 17] ⟨areaIndex (2,4,9),true,(130819/1000000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(130819/1000000)⟩, ⟨areaIndex (4,5,7),true,(304491/1000000)⟩, ⟨areaIndex (2,4,8),true,(146673/500000)⟩,
   ⟨areaIndex (0,4,9),true,(46223/125000)⟩, ⟨areaIndex (0,3,4),true,(75391/250000)⟩, ⟨areaIndex (0,4,7),false,(38059/62500)⟩,
   ⟨areaIndex (0,2,3),false,(443067/500000)⟩, ⟨areaIndex (4,7,9),true,(131481/1000000)⟩, ⟨areaIndex (0,2,7),true,(179633/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(53673/500000)⟩, ⟨areaIndex (0,8,9),true,(138329/1000000)⟩, ⟨areaIndex (2,5,8),true,(144457/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 18,[14],⟨areaIndex (2,4,5),false,(54991/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[286, 3, 311, 22, 286],⟨areaIndex (0,2,8),false,(495231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[287, 4, 312, 23, 8, 257],⟨areaIndex (2,3,8),false,(640397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[288, 5, 313, 24, 314, 302],⟨areaIndex (4,5,8),true,(104157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[288, 298, 312, 12, 316, 21, 29],⟨areaIndex (3,7,8),true,(136337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[288, 17, 315, 317, 313, 32, 12],⟨areaIndex (7,8,9),true,(101331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[287, 308, 311, 312, 28, 27, 318],⟨areaIndex (0,7,8),true,(56649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 2, 302, 309, 229, 320, 316],⟨areaIndex (0,5,7),true,(5233/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 9, 23, 306, 265, 301],⟨areaIndex (3,5,7),false,(326047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 10, 24, 307, 8],⟨areaIndex (4,5,7),false,(323463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[28, 19, 305, 308, 333, 331, 32],⟨areaIndex (0,1,7),true,(21327/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[29, 20, 306, 309, 266, 31],⟨areaIndex (3,4,7),false,(9839/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(9839/40000)⟩, ⟨areaIndex (0,1,7),true,(21327/200000)⟩, ⟨areaIndex (4,5,7),false,(323463/500000)⟩,
   ⟨areaIndex (3,5,7),false,(326047/500000)⟩, ⟨areaIndex (0,5,7),true,(5233/40000)⟩, ⟨areaIndex (0,7,8),true,(56649/500000)⟩,
   ⟨areaIndex (7,8,9),true,(101331/1000000)⟩, ⟨areaIndex (3,7,8),true,(136337/1000000)⟩, ⟨areaIndex (4,5,8),true,(104157/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(640397/1000000)⟩, ⟨areaIndex (0,2,8),false,(495231/1000000)⟩, ⟨areaIndex (2,4,5),false,(54991/62500)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 300, 7, 303, 334, 332, 1],⟨areaIndex (0,1,8),true,(13263/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 301, 22, 9, 32, 235, 21],⟨areaIndex (0,2,8),true,(57853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 302, 23, 10, 270, 2],⟨areaIndex (3,4,8),false,(252347/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 310],⟨areaIndex (0,2,4),true,(178287/250000)⟩⟩,
   .regular ⟨.polynomial 1,[301, 2, 326],⟨areaIndex (2,4,8),false,(111433/200000)⟩⟩, .regular ⟨.polynomial 22,[319, 312, 12],⟨areaIndex (2,3,8),true,(322337/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[313, 312, 12],⟨areaIndex (2,8,9),true,(287331/1000000)⟩⟩, .regular ⟨.polynomial 5,[318, 314, 317, 30, 2],⟨areaIndex (2,5,7),true,(8747/62500)⟩⟩,
   .regular ⟨.polynomial 26,[4, 312, 24, 20, 302],⟨areaIndex (2,3,4),true,(120177/1000000)⟩⟩, .regular ⟨.polynomial 38,[23, 313, 21, 33, 276],⟨areaIndex (4,8,9),true,(138559/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[334, 24, 332, 4, 20],⟨areaIndex (3,4,8),true,(115619/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 333, 311, 7, 318, 334, 28],⟨areaIndex (2,5,8),true,(144491/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(144491/1000000)⟩, ⟨areaIndex (3,4,8),true,(115619/1000000)⟩, ⟨areaIndex (4,8,9),true,(138559/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(120177/1000000)⟩, ⟨areaIndex (2,5,7),true,(8747/62500)⟩, ⟨areaIndex (2,8,9),true,(287331/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(322337/1000000)⟩, ⟨areaIndex (2,4,8),false,(111433/200000)⟩, ⟨areaIndex (0,2,4),true,(178287/250000)⟩,
   ⟨areaIndex (3,4,8),false,(252347/1000000)⟩, ⟨areaIndex (0,2,8),true,(57853/250000)⟩, ⟨areaIndex (0,1,8),true,(13263/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[327, 332, 248, 32, 324, 16, 300],⟨areaIndex (0,3,7),true,(72753/500000)⟩⟩, .regular ⟨.polynomial 28,[317, 11, 25, 337, 325, 335, 280],⟨areaIndex (0,8,9),true,(69177/500000)⟩⟩,
   .regular ⟨.polynomial 29,[324, 0, 321, 29, 28, 334, 310],⟨areaIndex (4,7,8),true,(107403/1000000)⟩⟩, .regular ⟨.polynomial 30,[31, 322, 337, 329, 339, 325, 12],⟨areaIndex (0,2,7),true,(89843/500000)⟩⟩,
   .regular ⟨.polynomial 42,[0, 3, 330],⟨areaIndex (0,2,3),true,(26137/62500)⟩⟩, .regular ⟨.polynomial 13,[341, 339, 6],⟨areaIndex (0,3,4),true,(301619/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[340, 4, 8],⟨areaIndex (0,4,9),true,(369913/1000000)⟩⟩, .regular ⟨.polynomial 33,[329, 326, 4],⟨areaIndex (2,4,8),true,(293403/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 5, 320],⟨areaIndex (4,5,7),true,(3807/12500)⟩⟩, .support 34 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [14, 16] ⟨areaIndex (2,4,9),true,(130839/1000000)⟩,
   .regular ⟨.polynomial 18,[13],⟨areaIndex (2,4,5),false,(879823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[320, 3, 345, 21, 346, 334],⟨areaIndex (4,5,8),true,(104163/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(104163/1000000)⟩, ⟨areaIndex (2,4,5),false,(879823/1000000)⟩, ⟨areaIndex (2,4,9),true,(130839/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(3807/12500)⟩, ⟨areaIndex (2,4,8),true,(293403/1000000)⟩, ⟨areaIndex (0,4,9),true,(369913/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(301619/1000000)⟩, ⟨areaIndex (0,2,3),true,(26137/62500)⟩, ⟨areaIndex (0,2,7),true,(89843/500000)⟩,
   ⟨areaIndex (4,7,8),true,(107403/1000000)⟩, ⟨areaIndex (0,8,9),true,(69177/500000)⟩, ⟨areaIndex (0,3,7),true,(72753/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[317, 338, 341, 342, 23, 22, 348],⟨areaIndex (0,7,8),true,(14163/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[2, 4, 17, 335, 2],⟨areaIndex (4,5,7),false,(646871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[21, 11, 333, 336, 293, 23],⟨areaIndex (3,4,7),false,(245969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 327, 12, 3, 23, 261, 11],⟨areaIndex (0,2,8),true,(23143/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 328, 13, 4, 296, 1],⟨areaIndex (3,4,8),false,(252341/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 336],⟨areaIndex (0,2,4),true,(356577/500000)⟩⟩,
   .regular ⟨.polynomial 1,[327, 2, 352],⟨areaIndex (2,4,8),false,(557147/1000000)⟩⟩, .regular ⟨.polynomial 5,[342, 338, 341, 19, 0],⟨areaIndex (2,5,7),true,(69981/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 336, 14, 344, 299],⟨areaIndex (0,3,9),true,(109383/500000)⟩⟩, .regular ⟨.polynomial 26,[3, 337, 15, 11, 327],⟨areaIndex (2,3,4),true,(120193/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[338, 6, 12, 358, 346, 356, 301],⟨areaIndex (0,8,9),true,(69183/500000)⟩⟩, .regular ⟨.polynomial 29,[345, 0, 342, 16, 15, 355, 331],⟨areaIndex (4,7,8),true,(10743/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(10743/100000)⟩, ⟨areaIndex (0,8,9),true,(69183/500000)⟩, ⟨areaIndex (2,3,4),true,(120193/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(109383/500000)⟩, ⟨areaIndex (2,5,7),true,(69981/500000)⟩, ⟨areaIndex (2,4,8),false,(557147/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(356577/500000)⟩, ⟨areaIndex (3,4,8),false,(252341/1000000)⟩, ⟨areaIndex (0,2,8),true,(23143/100000)⟩,
   ⟨areaIndex (3,4,7),false,(245969/1000000)⟩, ⟨areaIndex (4,5,7),false,(646871/1000000)⟩, ⟨areaIndex (0,7,8),true,(14163/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[18, 343, 358, 350, 360, 346, 7],⟨areaIndex (0,2,7),true,(179711/1000000)⟩⟩, .regular ⟨.polynomial 33,[347, 344, 1],⟨areaIndex (2,4,8),true,(29343/100000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 2, 338],⟨areaIndex (4,5,7),true,(304593/1000000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (2,4,5),false,(879807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[337, 2, 362, 12, 363, 351],⟨areaIndex (4,5,8),true,(52083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[1, 2, 9, 351, 1],⟨areaIndex (4,5,7),false,(129369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[0, 342, 6, 1, 12, 276, 5],⟨areaIndex (0,2,8),true,(115719/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(115719/500000)⟩, ⟨areaIndex (4,5,7),false,(129369/200000)⟩, ⟨areaIndex (4,5,8),true,(52083/500000)⟩,
   ⟨areaIndex (2,4,5),false,(879807/1000000)⟩, ⟨areaIndex (4,5,7),true,(304593/1000000)⟩, ⟨areaIndex (2,4,8),true,(29343/100000)⟩,
   ⟨areaIndex (0,2,7),true,(179711/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(115719/500000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(109383/500000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(29343/100000)⟩, ⟨areaIndex (4,5,8),true,(52083/500000)⟩]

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
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmpppStage0
