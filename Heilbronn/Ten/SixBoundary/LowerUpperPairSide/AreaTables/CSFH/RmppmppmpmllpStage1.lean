module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((3753/31250),(211427/1000000)), ((21139/200000),(201133/500000)), ((394361/500000),(876029/1000000)), ((61203/100000),(226691/250000)), ((394361/500000),(876029/1000000)), ((908669/1000000),(1)), ((105693/1000000),(46567/100000)), ((165721/500000),(345663/500000)), ((2797/6250),(157081/200000)), ((45929/200000),(9184/15625)), ((206697/1000000),(679461/2000000)), ((146739/200000),(887729/1000000)), ((231947/250000),(1)), ((157077/1000000),(466811/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) true, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true,
   Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false,
   Bracket.fact (5,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(93718423521/125000000000)⟩, ⟨areaIndex (3,5,9),false,(47276234877/62500000000)⟩, ⟨areaIndex (2,5,8),false,(584373470049/2000000000000)⟩,
   ⟨areaIndex (2,4,8),false,(167333/250000)⟩, ⟨areaIndex (2,4,5),false,(876029/1000000)⟩, ⟨areaIndex (2,3,9),false,(79196184993/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(115807839451/125000000000)⟩, ⟨areaIndex (0,8,9),false,(759989138243/1000000000000)⟩, ⟨areaIndex (0,5,9),false,(27497/31250)⟩,
   ⟨areaIndex (0,5,8),false,(18683139117/62500000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(510020815559/2000000000000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(897983/2000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(394361/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(2095938369/5000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(123971/1000000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(348621/500000)⟩,
   ⟨areaIndex (0,2,8),true,(91125117623/200000000000)⟩, ⟨areaIndex (0,2,4),true,(394361/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (93718423521/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (47276234877/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (584373470049/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (167333/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (876029/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (79196184993/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (115807839451/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (759989138243/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (27497/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (18683139117/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (510020815559/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (897983/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (394361/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (2095938369/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (123971/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (348621/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (91125117623/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (394361/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 4 3 5 8 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 7 0 5 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .affine (2,5,7,9)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (3,5,8,9)

def clause9 : Clause := [(relation9.index facts false).getD []]

def terms10 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (2,5,9) 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .fan (3,5,9) 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,3,5,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (4,5,6,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[37, 22, 36, 25, 3],⟨areaIndex (0,2,7),true,(34579/200000)⟩⟩, .regular ⟨.polynomial 1,[31, 24, 28, 27, 7],⟨areaIndex (2,4,9),true,(58253/500000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 12, 33, 19, 11],⟨areaIndex (3,5,9),true,(108207/250000)⟩⟩, .regular ⟨.polynomial 3,[37, 13, 34, 19, 3],⟨areaIndex (0,5,8),true,(172169/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 14, 27, 20, 4],⟨areaIndex (2,5,8),true,(66221/500000)⟩⟩, .regular ⟨.polynomial 5,[29, 17, 27, 21, 7],⟨areaIndex (4,7,8),true,(17251/100000)⟩⟩,
   .regular ⟨.polynomial 6,[23, 4, 16, 36, 3, 30, 10],⟨areaIndex (3,8,9),true,(123683/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 28, 17, 6, 38, 29, 14],⟨areaIndex (2,5,7),true,(2543/20000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 29, 19],⟨areaIndex (2,5,9),true,(6263/20000)⟩⟩, .regular ⟨.polynomial 9,[26, 2, 19],⟨areaIndex (3,5,9),true,(216683/500000)⟩⟩,
   .regular ⟨.polynomial 10,[44],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 11,[30],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (3,5,9),true,(216683/500000)⟩,
   ⟨areaIndex (2,5,9),true,(6263/20000)⟩, ⟨areaIndex (2,5,7),true,(2543/20000)⟩, ⟨areaIndex (3,8,9),true,(123683/500000)⟩,
   ⟨areaIndex (4,7,8),true,(17251/100000)⟩, ⟨areaIndex (2,5,8),true,(66221/500000)⟩, ⟨areaIndex (0,5,8),true,(172169/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(108207/250000)⟩, ⟨areaIndex (2,4,9),true,(58253/500000)⟩, ⟨areaIndex (0,2,7),true,(34579/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[0, 29, 7, 40, 42, 16],⟨areaIndex (2,4,8),false,(640183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[1, 30, 8, 41, 39, 32],⟨areaIndex (4,5,8),true,(23613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[18, 0, 9, 38, 41, 32, 4],⟨areaIndex (3,8,9),true,(267447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 9, 37, 40, 41, 10],⟨areaIndex (2,5,7),true,(66909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[17, 26, 1, 33, 46, 20, 14],⟨areaIndex (2,4,8),false,(157763/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[17, 27, 31, 3, 43, 8],⟨areaIndex (2,5,8),true,(34321/250000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 39, 29],⟨areaIndex (2,5,9),true,(159909/500000)⟩⟩, .regular ⟨.polynomial 13,[36, 4, 29],⟨areaIndex (3,5,9),true,(453447/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[50, 1, 47, 46, 8],⟨areaIndex (2,4,9),true,(24917/200000)⟩⟩, .regular ⟨.polynomial 14,[10, 7, 55, 3, 25],⟨areaIndex (0,5,8),true,(183583/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 26, 11, 8, 56],⟨areaIndex (2,5,8),false,(56577/200000)⟩⟩, .regular ⟨.polynomial 15,[12, 33, 1, 4, 31],⟨areaIndex (2,5,8),true,(140077/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(140077/1000000)⟩, ⟨areaIndex (2,5,8),false,(56577/200000)⟩, ⟨areaIndex (0,5,8),true,(183583/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(24917/200000)⟩, ⟨areaIndex (3,5,9),true,(453447/1000000)⟩, ⟨areaIndex (2,5,9),true,(159909/500000)⟩,
   ⟨areaIndex (2,5,8),true,(34321/250000)⟩, ⟨areaIndex (2,4,8),false,(157763/250000)⟩, ⟨areaIndex (2,5,7),true,(66909/500000)⟩,
   ⟨areaIndex (3,8,9),true,(267447/1000000)⟩, ⟨areaIndex (4,5,8),true,(23613/250000)⟩, ⟨areaIndex (2,4,8),false,(640183/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 16,[50, 41, 0, 43, 12],⟨areaIndex (4,5,8),true,(19047/200000)⟩⟩, .regular ⟨.polynomial 5,[49, 37, 47, 0, 2],⟨areaIndex (4,7,8),true,(178917/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 31, 7],⟨areaIndex (3,5,9),false,(29823/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[31, 2, 3, 51, 16, 61],⟨areaIndex (0,5,8),true,(11651/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[32, 3, 4, 52, 55, 46, 8],⟨areaIndex (3,8,9),true,(13887/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[12, 3, 51, 54, 55, 5],⟨areaIndex (2,5,7),true,(136879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 40, 1, 47, 60, 34, 9],⟨areaIndex (2,4,8),false,(626481/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 52, 42],⟨areaIndex (2,5,9),true,(322879/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[49, 3, 42],⟨areaIndex (3,5,9),true,(23187/50000)⟩⟩, .regular ⟨.polynomial 1,[63, 1, 60, 59, 21],⟨areaIndex (2,4,9),true,(31251/250000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 38, 23, 9, 68],⟨areaIndex (2,5,8),false,(141051/500000)⟩⟩, .regular ⟨.polynomial 15,[24, 45, 7, 3, 43],⟨areaIndex (2,5,8),true,(35439/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(35439/250000)⟩, ⟨areaIndex (2,5,8),false,(141051/500000)⟩, ⟨areaIndex (2,4,9),true,(31251/250000)⟩,
   ⟨areaIndex (3,5,9),true,(23187/50000)⟩, ⟨areaIndex (2,5,9),true,(322879/1000000)⟩, ⟨areaIndex (2,4,8),false,(626481/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(136879/1000000)⟩, ⟨areaIndex (3,8,9),true,(13887/50000)⟩, ⟨areaIndex (0,5,8),true,(11651/62500)⟩,
   ⟨areaIndex (3,5,9),false,(29823/40000)⟩, ⟨areaIndex (4,7,8),true,(178917/1000000)⟩, ⟨areaIndex (4,5,8),true,(19047/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 16,[62, 53, 0, 55, 24],⟨areaIndex (4,5,8),true,(95407/1000000)⟩⟩, .regular ⟨.polynomial 5,[61, 49, 59, 0, 2],⟨areaIndex (4,7,8),true,(17947/100000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 43, 6],⟨areaIndex (3,5,9),false,(371257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[43, 2, 3, 63, 28, 73],⟨areaIndex (0,5,8),true,(187883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[44, 3, 4, 64, 67, 58, 7],⟨areaIndex (3,8,9),true,(56603/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 63, 66, 67, 5],⟨areaIndex (2,5,7),true,(138127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 52, 1, 59, 72, 46, 8],⟨areaIndex (2,4,8),false,(3127/5000)⟩⟩, .regular ⟨.polynomial 12,[1, 64, 54],⟨areaIndex (2,5,9),true,(324127/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[61, 3, 54],⟨areaIndex (3,5,9),true,(93803/200000)⟩⟩, .regular ⟨.polynomial 1,[75, 1, 72, 71, 33],⟨areaIndex (2,4,9),true,(62587/500000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 50, 35, 9, 80],⟨areaIndex (2,5,8),false,(28193/100000)⟩⟩, .regular ⟨.polynomial 15,[36, 57, 7, 3, 55],⟨areaIndex (2,5,8),true,(891/6250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(891/6250)⟩, ⟨areaIndex (2,5,8),false,(28193/100000)⟩, ⟨areaIndex (2,4,9),true,(62587/500000)⟩,
   ⟨areaIndex (3,5,9),true,(93803/200000)⟩, ⟨areaIndex (2,5,9),true,(324127/1000000)⟩, ⟨areaIndex (2,4,8),false,(3127/5000)⟩,
   ⟨areaIndex (2,5,7),true,(138127/1000000)⟩, ⟨areaIndex (3,8,9),true,(56603/200000)⟩, ⟨areaIndex (0,5,8),true,(187883/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(371257/500000)⟩, ⟨areaIndex (4,7,8),true,(17947/100000)⟩, ⟨areaIndex (4,5,8),true,(95407/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 16,[74, 65, 0, 67, 36],⟨areaIndex (4,5,8),true,(95489/1000000)⟩⟩, .regular ⟨.polynomial 5,[73, 61, 71, 0, 2],⟨areaIndex (4,7,8),true,(179607/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[38, 55, 6],⟨areaIndex (3,5,9),false,(370633/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[55, 2, 3, 75, 40, 85],⟨areaIndex (0,5,8),true,(37717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[56, 3, 4, 76, 79, 70, 7],⟨areaIndex (3,8,9),true,(285719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 75, 78, 79, 5],⟨areaIndex (2,5,7),true,(69243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 64, 1, 71, 84, 58, 8],⟨areaIndex (2,4,8),false,(156239/250000)⟩⟩, .regular ⟨.polynomial 12,[1, 76, 66],⟨areaIndex (2,5,9),true,(162243/500000)⟩⟩,
   .regular ⟨.polynomial 13,[73, 3, 66],⟨areaIndex (3,5,9),true,(471719/1000000)⟩⟩, .regular ⟨.polynomial 1,[87, 1, 84, 83, 45],⟨areaIndex (2,4,9),true,(125223/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 62, 47, 9, 92],⟨areaIndex (2,5,8),false,(35231/125000)⟩⟩, .regular ⟨.polynomial 15,[48, 69, 7, 3, 67],⟨areaIndex (2,5,8),true,(8931/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(8931/62500)⟩, ⟨areaIndex (2,5,8),false,(35231/125000)⟩, ⟨areaIndex (2,4,9),true,(125223/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(471719/1000000)⟩, ⟨areaIndex (2,5,9),true,(162243/500000)⟩, ⟨areaIndex (2,4,8),false,(156239/250000)⟩,
   ⟨areaIndex (2,5,7),true,(69243/500000)⟩, ⟨areaIndex (3,8,9),true,(285719/1000000)⟩, ⟨areaIndex (0,5,8),true,(37717/200000)⟩,
   ⟨areaIndex (3,5,9),false,(370633/500000)⟩, ⟨areaIndex (4,7,8),true,(179607/1000000)⟩, ⟨areaIndex (4,5,8),true,(95489/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[86, 77, 0, 79, 48],⟨areaIndex (4,5,8),true,(23881/250000)⟩⟩, .regular ⟨.polynomial 5,[85, 73, 83, 0, 2],⟨areaIndex (4,7,8),true,(179671/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[50, 67, 6],⟨areaIndex (3,5,9),false,(740907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[67, 2, 3, 87, 52, 97],⟨areaIndex (0,5,8),true,(94439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[68, 3, 4, 88, 91, 82, 7],⟨areaIndex (3,8,9),true,(57421/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 87, 90, 91, 5],⟨areaIndex (2,5,7),true,(69317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 76, 1, 83, 96, 70, 8],⟨areaIndex (2,4,8),false,(624829/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 88, 78],⟨areaIndex (2,5,9),true,(162317/500000)⟩⟩,
   .regular ⟨.polynomial 13,[85, 3, 78],⟨areaIndex (3,5,9),true,(94621/200000)⟩⟩, .regular ⟨.polynomial 1,[99, 1, 96, 95, 57],⟨areaIndex (2,4,9),true,(31311/250000)⟩⟩,
   .regular ⟨.polynomial 14,[79, 74, 59, 9, 104],⟨areaIndex (2,5,8),false,(281813/1000000)⟩⟩, .regular ⟨.polynomial 15,[60, 81, 7, 3, 79],⟨areaIndex (2,5,8),true,(35759/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(35759/250000)⟩, ⟨areaIndex (2,5,8),false,(281813/1000000)⟩, ⟨areaIndex (2,4,9),true,(31311/250000)⟩,
   ⟨areaIndex (3,5,9),true,(94621/200000)⟩, ⟨areaIndex (2,5,9),true,(162317/500000)⟩, ⟨areaIndex (2,4,8),false,(624829/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(69317/500000)⟩, ⟨areaIndex (3,8,9),true,(57421/200000)⟩, ⟨areaIndex (0,5,8),true,(94439/500000)⟩,
   ⟨areaIndex (3,5,9),false,(740907/1000000)⟩, ⟨areaIndex (4,7,8),true,(179671/1000000)⟩, ⟨areaIndex (4,5,8),true,(23881/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[98, 89, 0, 91, 60],⟨areaIndex (4,5,8),true,(47769/500000)⟩⟩, .regular ⟨.polynomial 5,[97, 85, 95, 0, 2],⟨areaIndex (4,7,8),true,(89849/500000)⟩⟩,
   .regular ⟨.polynomial 17,[62, 79, 6],⟨areaIndex (3,5,9),false,(740759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[79, 2, 3, 99, 64, 109],⟨areaIndex (0,5,8),true,(189/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[80, 3, 4, 100, 103, 94, 7],⟨areaIndex (3,8,9),true,(57563/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 99, 102, 103, 5],⟨areaIndex (2,5,7),true,(138683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 88, 1, 95, 108, 82, 8],⟨areaIndex (2,4,8),false,(78097/125000)⟩⟩, .regular ⟨.polynomial 12,[1, 100, 90],⟨areaIndex (2,5,9),true,(324683/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[97, 3, 90],⟨areaIndex (3,5,9),true,(94763/200000)⟩⟩, .regular ⟨.polynomial 1,[111, 1, 108, 107, 69],⟨areaIndex (2,4,9),true,(501/4000)⟩⟩,
   .regular ⟨.polynomial 14,[91, 86, 71, 9, 116],⟨areaIndex (2,5,8),false,(281799/1000000)⟩⟩, .regular ⟨.polynomial 15,[72, 93, 7, 3, 91],⟨areaIndex (2,5,8),true,(143091/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(143091/1000000)⟩, ⟨areaIndex (2,5,8),false,(281799/1000000)⟩, ⟨areaIndex (2,4,9),true,(501/4000)⟩,
   ⟨areaIndex (3,5,9),true,(94763/200000)⟩, ⟨areaIndex (2,5,9),true,(324683/1000000)⟩, ⟨areaIndex (2,4,8),false,(78097/125000)⟩,
   ⟨areaIndex (2,5,7),true,(138683/1000000)⟩, ⟨areaIndex (3,8,9),true,(57563/200000)⟩, ⟨areaIndex (0,5,8),true,(189/1000)⟩,
   ⟨areaIndex (3,5,9),false,(740759/1000000)⟩, ⟨areaIndex (4,7,8),true,(89849/500000)⟩, ⟨areaIndex (4,5,8),true,(47769/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[110, 101, 0, 103, 72],⟨areaIndex (4,5,8),true,(11943/125000)⟩⟩, .regular ⟨.polynomial 5,[109, 97, 107, 0, 2],⟨areaIndex (4,7,8),true,(44927/250000)⟩⟩,
   .regular ⟨.polynomial 17,[74, 91, 6],⟨areaIndex (3,5,9),false,(74071/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[91, 2, 3, 111, 76, 121],⟨areaIndex (0,5,8),true,(189049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[92, 3, 4, 112, 115, 106, 7],⟨areaIndex (3,8,9),true,(288179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 111, 114, 115, 5],⟨areaIndex (2,5,7),true,(138703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 100, 1, 107, 120, 94, 8],⟨areaIndex (2,4,8),false,(312379/500000)⟩⟩, .regular ⟨.polynomial 12,[1, 112, 102],⟨areaIndex (2,5,9),true,(324703/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[109, 3, 102],⟨areaIndex (3,5,9),true,(474179/1000000)⟩⟩, .regular ⟨.polynomial 1,[123, 1, 120, 119, 81],⟨areaIndex (2,4,9),true,(125253/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[103, 98, 83, 9, 128],⟨areaIndex (2,5,8),false,(281793/1000000)⟩⟩, .regular ⟨.polynomial 15,[84, 105, 7, 3, 103],⟨areaIndex (2,5,8),true,(71557/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(71557/500000)⟩, ⟨areaIndex (2,5,8),false,(281793/1000000)⟩, ⟨areaIndex (2,4,9),true,(125253/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(474179/1000000)⟩, ⟨areaIndex (2,5,9),true,(324703/1000000)⟩, ⟨areaIndex (2,4,8),false,(312379/500000)⟩,
   ⟨areaIndex (2,5,7),true,(138703/1000000)⟩, ⟨areaIndex (3,8,9),true,(288179/1000000)⟩, ⟨areaIndex (0,5,8),true,(189049/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(74071/100000)⟩, ⟨areaIndex (4,7,8),true,(44927/250000)⟩, ⟨areaIndex (4,5,8),true,(11943/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[122, 113, 0, 115, 84],⟨areaIndex (4,5,8),true,(47773/500000)⟩⟩, .regular ⟨.polynomial 5,[121, 109, 119, 0, 2],⟨areaIndex (4,7,8),true,(179713/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[86, 103, 6],⟨areaIndex (3,5,9),false,(74069/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[103, 2, 3, 123, 88, 133],⟨areaIndex (0,5,8),true,(189069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[104, 3, 4, 124, 127, 118, 7],⟨areaIndex (3,8,9),true,(57673/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 123, 126, 127, 5],⟨areaIndex (2,5,7),true,(13871/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 112, 1, 119, 132, 106, 8],⟨areaIndex (2,4,8),false,(624751/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 124, 114],⟨areaIndex (2,5,9),true,(32471/100000)⟩⟩,
   .regular ⟨.polynomial 13,[121, 3, 114],⟨areaIndex (3,5,9),true,(94873/200000)⟩⟩, .regular ⟨.polynomial 1,[135, 1, 132, 131, 93],⟨areaIndex (2,4,9),true,(62627/500000)⟩⟩,
   .regular ⟨.polynomial 14,[115, 110, 95, 9, 140],⟨areaIndex (2,5,8),false,(281791/1000000)⟩⟩, .regular ⟨.polynomial 15,[96, 117, 7, 3, 115],⟨areaIndex (2,5,8),true,(143123/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(143123/1000000)⟩, ⟨areaIndex (2,5,8),false,(281791/1000000)⟩, ⟨areaIndex (2,4,9),true,(62627/500000)⟩,
   ⟨areaIndex (3,5,9),true,(94873/200000)⟩, ⟨areaIndex (2,5,9),true,(32471/100000)⟩, ⟨areaIndex (2,4,8),false,(624751/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(13871/100000)⟩, ⟨areaIndex (3,8,9),true,(57673/200000)⟩, ⟨areaIndex (0,5,8),true,(189069/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(74069/100000)⟩, ⟨areaIndex (4,7,8),true,(179713/1000000)⟩, ⟨areaIndex (4,5,8),true,(47773/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[134, 125, 0, 127, 96],⟨areaIndex (4,5,8),true,(95547/1000000)⟩⟩, .regular ⟨.polynomial 5,[133, 121, 131, 0, 2],⟨areaIndex (4,7,8),true,(35943/200000)⟩⟩,
   .regular ⟨.polynomial 17,[98, 115, 6],⟨areaIndex (3,5,9),false,(740683/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 126, 124],⟨areaIndex (4,5,6),true,(281547/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 2, 124],⟨areaIndex (4,5,7),true,(184131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[117, 4, 5, 137, 102, 147],⟨areaIndex (0,5,8),true,(189077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[118, 5, 6, 138, 141, 132, 9],⟨areaIndex (3,8,9),true,(288461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[12, 5, 137, 140, 141, 7],⟨areaIndex (2,5,7),true,(138713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[5, 126, 1, 133, 146, 120, 10],⟨areaIndex (2,4,8),false,(624749/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 138, 128],⟨areaIndex (2,5,9),true,(324713/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[135, 3, 128],⟨areaIndex (3,5,9),true,(474461/1000000)⟩⟩, .regular ⟨.polynomial 20,[145, 141, 144, 11, 2],⟨areaIndex (2,5,7),true,(69357/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(69357/500000)⟩, ⟨areaIndex (3,5,9),true,(474461/1000000)⟩, ⟨areaIndex (2,5,9),true,(324713/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(624749/1000000)⟩, ⟨areaIndex (2,5,7),true,(138713/1000000)⟩, ⟨areaIndex (3,8,9),true,(288461/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(189077/1000000)⟩, ⟨areaIndex (4,5,7),true,(184131/500000)⟩, ⟨areaIndex (4,5,6),true,(281547/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(740683/1000000)⟩, ⟨areaIndex (4,7,8),true,(35943/200000)⟩, ⟨areaIndex (4,5,8),true,(95547/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[109, 130, 6, 2, 128],⟨areaIndex (2,5,8),true,(71563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[125, 8, 1, 146, 158, 110],⟨areaIndex (0,2,7),true,(39713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[126, 13, 1, 146, 111, 156],⟨areaIndex (0,5,8),true,(189079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[6, 13, 145, 148, 112, 157, 0],⟨areaIndex (0,5,7),true,(204743/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(204743/500000)⟩, ⟨areaIndex (0,5,8),true,(189079/1000000)⟩, ⟨areaIndex (0,2,7),true,(39713/200000)⟩,
   ⟨areaIndex (2,5,8),true,(71563/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,7),true,(39713/200000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(204743/500000)⟩, ⟨areaIndex (0,5,8),true,(189079/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(474461/1000000)⟩, ⟨areaIndex (4,5,6),true,(281547/1000000)⟩, ⟨areaIndex (4,5,7),true,(184131/500000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpStage1
