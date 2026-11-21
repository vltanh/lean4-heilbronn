module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(161163/250000)), ((21139/200000),(201211/500000)), ((459417/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((3347/8000),(881851/1000000)), ((173771/1000000),(683183/1000000)), ((39739/200000),(645551/1000000)), ((77367/250000),(823157/1000000)), ((71/100),(1)), ((119863/1000000),(279409/500000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(68280458587/100000000000)⟩, ⟨areaIndex (2,5,7),false,(736299884311/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (68280458587/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (736299884311/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 0 3 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 9 0 1 3 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 9 0 1 3 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 0 1 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,3,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (0,5,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,2,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 3 4 7 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,7,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 4 0 7 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 41, 15],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 33, 16],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 42, 45, 43, 14],⟨areaIndex (0,8,9),true,(109187/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 34, 51, 38, 10],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 32, 37, 33, 12],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 5,[53, 20, 45, 37, 7],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 20, 30, 1, 7],⟨areaIndex (3,5,8),true,(109661/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 22, 1, 25, 6],⟨areaIndex (3,4,8),true,(108793/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 23, 5, 39, 17],⟨areaIndex (1,8,9),true,(364/3125)⟩⟩, .regular ⟨.polynomial 9,[49, 22, 6, 25, 9],⟨areaIndex (0,7,9),true,(27349/250000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 23, 1, 26, 10],⟨areaIndex (1,7,9),true,(110389/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 42, 29, 59, 54, 43, 16],⟨areaIndex (0,8,9),true,(134157/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(134157/1000000)⟩, ⟨areaIndex (1,7,9),true,(110389/1000000)⟩, ⟨areaIndex (0,7,9),true,(27349/250000)⟩,
   ⟨areaIndex (1,8,9),true,(364/3125)⟩, ⟨areaIndex (3,4,8),true,(108793/1000000)⟩, ⟨areaIndex (3,5,8),true,(109661/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (0,8,9),true,(109187/1000000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 28, 45, 52, 58, 32, 14],⟨areaIndex (0,3,7),true,(99649/1000000)⟩⟩, .regular ⟨.polynomial 13,[62, 28, 57, 44, 58, 33, 22],⟨areaIndex (1,3,8),true,(34361/250000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 27, 45, 52, 10, 31, 23],⟨areaIndex (1,7,8),true,(23657/250000)⟩⟩, .regular ⟨.polynomial 15,[9, 53, 32],⟨areaIndex (0,4,7),true,(36393/125000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 48, 8],⟨areaIndex (1,3,4),true,(339237/1000000)⟩⟩, .regular ⟨.polynomial 17,[50, 6, 36],⟨areaIndex (1,3,9),true,(296389/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 3, 35],⟨areaIndex (1,4,7),true,(70157/250000)⟩⟩, .regular ⟨.polynomial 19,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[32, 12, 14, 64, 70, 57, 56],⟨areaIndex (1,2,8),true,(13747/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[33, 13, 15, 65, 67, 54, 2],⟨areaIndex (1,7,8),true,(22811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[34, 14, 16, 66, 18, 4, 53],⟨areaIndex (1,8,9),true,(94209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[33, 42, 13, 10, 73, 60, 58],⟨areaIndex (1,2,7),true,(2377/20000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(2377/20000)⟩, ⟨areaIndex (1,8,9),true,(94209/500000)⟩, ⟨areaIndex (1,7,8),true,(22811/200000)⟩,
   ⟨areaIndex (1,2,8),true,(13747/100000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,4,7),true,(70157/250000)⟩,
   ⟨areaIndex (1,3,9),true,(296389/1000000)⟩, ⟨areaIndex (1,3,4),true,(339237/1000000)⟩, ⟨areaIndex (0,4,7),true,(36393/125000)⟩,
   ⟨areaIndex (1,7,8),true,(23657/250000)⟩, ⟨areaIndex (1,3,8),true,(34361/250000)⟩, ⟨areaIndex (0,3,7),true,(99649/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[33, 40, 14, 8, 72, 26],⟨areaIndex (1,4,7),false,(677483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[33, 53, 58, 1, 31, 29],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[29, 45, 15, 59, 71, 70, 14],⟨areaIndex (0,7,8),true,(98437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 44, 5, 59, 74, 69, 66],⟨areaIndex (0,5,8),true,(29633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[30, 43, 5, 60, 30],⟨areaIndex (4,8,9),false,(612887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 43, 7, 59, 12, 51, 50],⟨areaIndex (3,4,8),true,(120631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 25, 55, 58, 80, 79, 77],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 24, 55, 58, 81, 80, 78],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[3, 45, 48, 49, 72, 20],⟨areaIndex (0,7,9),true,(25133/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 46, 49, 50, 69, 12, 68],⟨areaIndex (1,2,7),true,(127971/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 47],⟨areaIndex (0,4,9),true,(698287/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 48],⟨areaIndex (1,4,9),true,(142781/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(142781/200000)⟩, ⟨areaIndex (0,4,9),true,(698287/1000000)⟩, ⟨areaIndex (1,2,7),true,(127971/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(25133/200000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(11707/100000)⟩,
   ⟨areaIndex (3,4,8),true,(120631/1000000)⟩, ⟨areaIndex (4,8,9),false,(612887/1000000)⟩, ⟨areaIndex (0,5,8),true,(29633/250000)⟩,
   ⟨areaIndex (0,7,8),true,(98437/1000000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,4,7),false,(677483/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[23, 3, 55],⟨areaIndex (0,3,9),true,(159157/500000)⟩⟩, .regular ⟨.polynomial 23,[9, 10, 51],⟨areaIndex (0,5,7),true,(309969/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 71, 66],⟨areaIndex (1,2,3),true,(313971/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 71, 65],⟨areaIndex (1,2,4),true,(32347/100000)⟩⟩,
   .regular ⟨.polynomial 26,[26, 72, 10],⟨areaIndex (1,3,4),true,(14043/40000)⟩⟩, .regular ⟨.polynomial 3,[91, 5, 89, 76, 48],⟨areaIndex (0,1,9),true,(307/3125)⟩⟩,
   .regular ⟨.polynomial 5,[90, 57, 7, 74, 44],⟨areaIndex (0,4,8),true,(105589/1000000)⟩⟩, .regular ⟨.polynomial 27,[29, 58, 75, 61, 41],⟨areaIndex (3,4,8),true,(15387/125000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 57, 32, 60, 15],⟨areaIndex (0,7,9),true,(25263/200000)⟩⟩, .regular ⟨.polynomial 10,[9, 58, 22, 61, 16],⟨areaIndex (1,7,9),true,(136919/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[59, 5, 61, 79, 62, 32, 49],⟨areaIndex (4,7,8),true,(101399/1000000)⟩⟩, .regular ⟨.polynomial 11,[91, 11, 65, 95, 10, 79, 52],⟨areaIndex (0,8,9),true,(28063/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(28063/200000)⟩, ⟨areaIndex (4,7,8),true,(101399/1000000)⟩, ⟨areaIndex (1,7,9),true,(136919/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(25263/200000)⟩, ⟨areaIndex (3,4,8),true,(15387/125000)⟩, ⟨areaIndex (0,4,8),true,(105589/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(307/3125)⟩, ⟨areaIndex (1,3,4),true,(14043/40000)⟩, ⟨areaIndex (1,2,4),true,(32347/100000)⟩,
   ⟨areaIndex (1,2,3),true,(313971/1000000)⟩, ⟨areaIndex (0,5,7),true,(309969/1000000)⟩, ⟨areaIndex (0,3,9),true,(159157/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[97, 63, 92, 12, 16, 68, 57],⟨areaIndex (1,3,8),true,(28079/200000)⟩⟩, .regular ⟨.polynomial 15,[6, 22, 2],⟨areaIndex (0,4,7),true,(12217/40000)⟩⟩,
   .regular ⟨.polynomial 29,[59, 5, 66],⟨areaIndex (0,4,7),false,(330411/500000)⟩⟩, .regular ⟨.polynomial 16,[2, 83, 7],⟨areaIndex (1,3,4),true,(356491/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[84, 30, 5],⟨areaIndex (1,4,7),true,(154227/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 69, 66],⟨areaIndex (4,8,9),true,(287399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[66, 10, 11, 98, 104, 15, 14],⟨areaIndex (1,2,8),true,(18377/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[67, 11, 12, 99, 24, 88, 2],⟨areaIndex (1,7,8),true,(7547/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[5, 9, 29, 13, 14, 20, 10],⟨areaIndex (1,8,9),true,(19613/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[66, 73, 12, 7, 105, 59],⟨areaIndex (1,4,7),false,(165073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[61, 77, 12, 91, 26, 102, 10],⟨areaIndex (0,7,8),true,(10031/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 12, 3, 91, 106, 101, 21],⟨areaIndex (0,5,8),true,(123559/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(123559/1000000)⟩, ⟨areaIndex (0,7,8),true,(10031/100000)⟩, ⟨areaIndex (1,4,7),false,(165073/250000)⟩,
   ⟨areaIndex (1,8,9),true,(19613/100000)⟩, ⟨areaIndex (1,7,8),true,(7547/62500)⟩, ⟨areaIndex (1,2,8),true,(18377/125000)⟩,
   ⟨areaIndex (4,8,9),true,(287399/1000000)⟩, ⟨areaIndex (1,4,7),true,(154227/500000)⟩, ⟨areaIndex (1,3,4),true,(356491/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(330411/500000)⟩, ⟨areaIndex (0,4,7),true,(12217/40000)⟩, ⟨areaIndex (1,3,8),true,(28079/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[62, 6, 3, 92, 62],⟨areaIndex (1,8,9),false,(256953/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[63, 7, 4, 93, 9, 81],⟨areaIndex (3,4,8),true,(24847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[64, 8, 5, 94, 64],⟨areaIndex (4,8,9),false,(24207/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 76, 79, 16, 23, 8, 98],⟨areaIndex (1,2,7),true,(68359/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 77],⟨areaIndex (0,4,9),true,(2188/3125)⟩⟩, .regular ⟨.polynomial 21,[9, 78],⟨areaIndex (1,4,9),true,(360301/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 7, 80],⟨areaIndex (0,5,7),true,(316869/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 100, 95],⟨areaIndex (1,2,3),true,(161359/500000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 100, 94],⟨areaIndex (1,2,4),true,(41627/125000)⟩⟩, .regular ⟨.polynomial 26,[20, 101, 7],⟨areaIndex (1,3,4),true,(35763/100000)⟩⟩,
   .regular ⟨.polynomial 3,[120, 4, 118, 105, 77],⟨areaIndex (0,1,9),true,(49521/500000)⟩⟩, .regular ⟨.polynomial 5,[119, 17, 6, 103, 73],⟨areaIndex (0,4,8),true,(106777/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(106777/1000000)⟩, ⟨areaIndex (0,1,9),true,(49521/500000)⟩, ⟨areaIndex (1,3,4),true,(35763/100000)⟩,
   ⟨areaIndex (1,2,4),true,(41627/125000)⟩, ⟨areaIndex (1,2,3),true,(161359/500000)⟩, ⟨areaIndex (0,5,7),true,(316869/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(360301/500000)⟩, ⟨areaIndex (0,4,9),true,(2188/3125)⟩, ⟨areaIndex (1,2,7),true,(68359/500000)⟩,
   ⟨areaIndex (4,8,9),false,(24207/40000)⟩, ⟨areaIndex (3,4,8),true,(24847/200000)⟩, ⟨areaIndex (1,8,9),false,(256953/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 27,[23, 18, 104, 90, 11],⟨areaIndex (3,4,8),true,(32251/250000)⟩⟩, .regular ⟨.polynomial 9,[8, 86, 25, 89, 10],⟨areaIndex (0,7,9),true,(129159/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 87, 17, 90, 11],⟨areaIndex (1,7,9),true,(70439/500000)⟩⟩, .regular ⟨.polynomial 28,[88, 5, 21, 108, 91, 26, 78],⟨areaIndex (4,7,8),true,(20753/200000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 10, 89, 124, 2, 108, 18],⟨areaIndex (0,8,9),true,(2851/20000)⟩⟩, .regular ⟨.polynomial 13,[126, 23, 121, 11, 45, 97, 86],⟨areaIndex (1,3,8),true,(142737/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 19, 2],⟨areaIndex (0,4,7),true,(77713/250000)⟩⟩, .regular ⟨.polynomial 29,[88, 5, 95],⟨areaIndex (0,4,7),false,(328989/500000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 112, 7],⟨areaIndex (1,3,4),true,(364741/1000000)⟩⟩, .regular ⟨.polynomial 18,[113, 25, 5],⟨areaIndex (1,4,7),true,(317517/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 98, 95],⟨areaIndex (4,8,9),true,(57953/200000)⟩⟩, .regular ⟨.polynomial 32,[15],⟨areaIndex (1,2,5),true,(161359/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(161359/500000)⟩, ⟨areaIndex (4,8,9),true,(57953/200000)⟩, ⟨areaIndex (1,4,7),true,(317517/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(364741/1000000)⟩, ⟨areaIndex (0,4,7),false,(328989/500000)⟩, ⟨areaIndex (0,4,7),true,(77713/250000)⟩,
   ⟨areaIndex (1,3,8),true,(142737/1000000)⟩, ⟨areaIndex (0,8,9),true,(2851/20000)⟩, ⟨areaIndex (4,7,8),true,(20753/200000)⟩,
   ⟨areaIndex (1,7,9),true,(70439/500000)⟩, ⟨areaIndex (0,7,9),true,(129159/1000000)⟩, ⟨areaIndex (3,4,8),true,(32251/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[96, 11, 12, 128, 134, 16, 15],⟨areaIndex (1,2,8),true,(149531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[97, 12, 13, 129, 54, 118, 3],⟨areaIndex (1,7,8),true,(121941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[6, 10, 27, 14, 15, 20, 11],⟨areaIndex (1,8,9),true,(200589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[96, 103, 13, 8, 135, 89],⟨areaIndex (1,4,7),false,(328701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[96, 116, 121, 24, 4, 68],⟨areaIndex (2,5,7),false,(155167/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[92, 108, 14, 122, 57, 133, 12],⟨areaIndex (0,7,8),true,(50303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 14, 4, 122, 137, 132, 23],⟨areaIndex (0,5,8),true,(124669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[93, 8, 4, 123, 93],⟨areaIndex (1,8,9),false,(25577/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[94, 9, 5, 124, 94],⟨areaIndex (4,8,9),false,(150179/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 107, 116, 117, 122, 88],⟨areaIndex (3,5,8),true,(32523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 107, 110, 18, 25, 9, 129],⟨areaIndex (1,2,7),true,(138909/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 108],⟨areaIndex (0,4,9),true,(87557/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(87557/125000)⟩, ⟨areaIndex (1,2,7),true,(138909/1000000)⟩, ⟨areaIndex (3,5,8),true,(32523/250000)⟩,
   ⟨areaIndex (4,8,9),false,(150179/250000)⟩, ⟨areaIndex (1,8,9),false,(25577/50000)⟩, ⟨areaIndex (0,5,8),true,(124669/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(50303/500000)⟩, ⟨areaIndex (2,5,7),false,(155167/250000)⟩, ⟨areaIndex (1,4,7),false,(328701/500000)⟩,
   ⟨areaIndex (1,8,9),true,(200589/1000000)⟩, ⟨areaIndex (1,7,8),true,(121941/1000000)⟩, ⟨areaIndex (1,2,8),true,(149531/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[10, 109],⟨areaIndex (1,4,9),true,(721791/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 7, 111],⟨areaIndex (0,5,7),true,(12731/40000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 131, 126],⟨areaIndex (1,2,3),true,(324909/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 131, 125],⟨areaIndex (1,2,4),true,(335531/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[150, 3, 148, 135, 107],⟨areaIndex (0,1,9),true,(19837/200000)⟩⟩, .regular ⟨.polynomial 5,[149, 18, 5, 133, 103],⟨areaIndex (0,4,8),true,(107087/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[24, 19, 134, 120, 10],⟨areaIndex (3,4,8),true,(131577/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 116, 26, 119, 10],⟨areaIndex (0,7,9),true,(13051/100000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 117, 17, 120, 11],⟨areaIndex (1,7,9),true,(71399/500000)⟩⟩, .regular ⟨.polynomial 28,[118, 24, 22, 138, 121, 27, 108],⟨areaIndex (4,7,8),true,(52663/500000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 9, 119, 154, 2, 138, 18],⟨areaIndex (0,8,9),true,(71937/500000)⟩⟩, .regular ⟨.polynomial 13,[156, 24, 151, 10, 75, 127, 116],⟨areaIndex (1,3,8),true,(143323/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(143323/1000000)⟩, ⟨areaIndex (0,8,9),true,(71937/500000)⟩, ⟨areaIndex (4,7,8),true,(52663/500000)⟩,
   ⟨areaIndex (1,7,9),true,(71399/500000)⟩, ⟨areaIndex (0,7,9),true,(13051/100000)⟩, ⟨areaIndex (3,4,8),true,(131577/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(107087/1000000)⟩, ⟨areaIndex (0,1,9),true,(19837/200000)⟩, ⟨areaIndex (1,2,4),true,(335531/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(324909/1000000)⟩, ⟨areaIndex (0,5,7),true,(12731/40000)⟩, ⟨areaIndex (1,4,9),true,(721791/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[6, 18, 2],⟨areaIndex (0,4,7),true,(313019/1000000)⟩⟩, .regular ⟨.polynomial 29,[118, 5, 125],⟨areaIndex (0,4,7),false,(656627/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 142, 7],⟨areaIndex (1,3,4),true,(3679/10000)⟩⟩, .regular ⟨.polynomial 18,[143, 25, 5],⟨areaIndex (1,4,7),true,(320267/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 128, 125],⟨areaIndex (4,8,9),true,(145663/500000)⟩⟩, .regular ⟨.polynomial 32,[14],⟨areaIndex (1,2,5),true,(324909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[126, 11, 12, 158, 83, 147, 2],⟨areaIndex (1,7,8),true,(30581/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[126, 21, 24, 159, 165, 16, 1],⟨areaIndex (1,2,8),true,(75177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[6, 10, 26, 14, 15, 19, 11],⟨areaIndex (1,8,9),true,(201691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[126, 133, 13, 8, 165, 119],⟨areaIndex (1,4,7),false,(656029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[126, 146, 151, 23, 4, 98],⟨areaIndex (2,5,7),false,(310187/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[122, 138, 14, 152, 87, 163, 12],⟨areaIndex (0,7,8),true,(100781/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(100781/1000000)⟩, ⟨areaIndex (2,5,7),false,(310187/500000)⟩, ⟨areaIndex (1,4,7),false,(656029/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(201691/1000000)⟩, ⟨areaIndex (1,2,8),true,(75177/500000)⟩, ⟨areaIndex (1,7,8),true,(30581/250000)⟩,
   ⟨areaIndex (1,2,5),true,(324909/1000000)⟩, ⟨areaIndex (4,8,9),true,(145663/500000)⟩, ⟨areaIndex (1,4,7),true,(320267/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(3679/10000)⟩, ⟨areaIndex (0,4,7),false,(656627/1000000)⟩, ⟨areaIndex (0,4,7),true,(313019/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 14, 5, 152, 167, 162, 22],⟨areaIndex (0,5,8),true,(24987/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[123, 8, 4, 153, 123],⟨areaIndex (1,8,9),false,(509979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[124, 9, 5, 154, 124],⟨areaIndex (4,8,9),false,(299807/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 137, 146, 147, 152, 118],⟨areaIndex (3,5,8),true,(130153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 137, 140, 18, 24, 8, 159],⟨areaIndex (1,2,7),true,(17439/125000)⟩⟩, .regular ⟨.polynomial 20,[5, 138],⟨areaIndex (0,4,9),true,(700631/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 139],⟨areaIndex (1,4,9),true,(361087/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 7, 141],⟨areaIndex (0,5,7),true,(79679/250000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 161, 156],⟨areaIndex (1,2,3),true,(40689/125000)⟩⟩, .regular ⟨.polynomial 25,[13, 161, 155],⟨areaIndex (1,2,4),true,(168177/500000)⟩⟩,
   .regular ⟨.polynomial 3,[180, 3, 178, 165, 137],⟨areaIndex (0,1,9),true,(99231/1000000)⟩⟩, .regular ⟨.polynomial 5,[179, 18, 5, 163, 133],⟨areaIndex (0,4,8),true,(10729/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(10729/100000)⟩, ⟨areaIndex (0,1,9),true,(99231/1000000)⟩, ⟨areaIndex (1,2,4),true,(168177/500000)⟩,
   ⟨areaIndex (1,2,3),true,(40689/125000)⟩, ⟨areaIndex (0,5,7),true,(79679/250000)⟩, ⟨areaIndex (1,4,9),true,(361087/500000)⟩,
   ⟨areaIndex (0,4,9),true,(700631/1000000)⟩, ⟨areaIndex (1,2,7),true,(17439/125000)⟩, ⟨areaIndex (3,5,8),true,(130153/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(299807/500000)⟩, ⟨areaIndex (1,8,9),false,(509979/1000000)⟩, ⟨areaIndex (0,5,8),true,(24987/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[24, 19, 164, 150, 10],⟨areaIndex (3,4,8),true,(132751/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 146, 26, 149, 10],⟨areaIndex (0,7,9),true,(65491/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 147, 17, 150, 11],⟨areaIndex (1,7,9),true,(143291/1000000)⟩⟩, .regular ⟨.polynomial 28,[148, 24, 22, 168, 151, 27, 138],⟨areaIndex (4,7,8),true,(106027/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 9, 149, 184, 2, 168, 18],⟨areaIndex (0,8,9),true,(72247/500000)⟩⟩, .regular ⟨.polynomial 13,[186, 24, 181, 10, 105, 157, 146],⟨areaIndex (1,3,8),true,(143667/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 18, 2],⟨areaIndex (0,4,7),true,(157049/500000)⟩⟩, .regular ⟨.polynomial 29,[148, 5, 155],⟨areaIndex (0,4,7),false,(131231/200000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 172, 7],⟨areaIndex (1,3,4),true,(184709/500000)⟩⟩, .regular ⟨.polynomial 18,[173, 26, 5],⟨areaIndex (1,4,7),true,(321351/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 158, 155],⟨areaIndex (4,8,9),true,(292027/1000000)⟩⟩, .regular ⟨.polynomial 32,[14],⟨areaIndex (1,2,5),true,(40689/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(40689/125000)⟩, ⟨areaIndex (4,8,9),true,(292027/1000000)⟩, ⟨areaIndex (1,4,7),true,(321351/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(184709/500000)⟩, ⟨areaIndex (0,4,7),false,(131231/200000)⟩, ⟨areaIndex (0,4,7),true,(157049/500000)⟩,
   ⟨areaIndex (1,3,8),true,(143667/1000000)⟩, ⟨areaIndex (0,8,9),true,(72247/500000)⟩, ⟨areaIndex (4,7,8),true,(106027/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(143291/1000000)⟩, ⟨areaIndex (0,7,9),true,(65491/500000)⟩, ⟨areaIndex (3,4,8),true,(132751/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[156, 11, 12, 188, 113, 177, 2],⟨areaIndex (1,7,8),true,(1531/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[156, 21, 24, 189, 195, 16, 1],⟨areaIndex (1,2,8),true,(150573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[6, 10, 26, 14, 15, 19, 11],⟨areaIndex (1,8,9),true,(40423/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[156, 163, 13, 8, 195, 149],⟨areaIndex (1,4,7),false,(13111/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[156, 176, 181, 23, 4, 128],⟨areaIndex (2,5,7),false,(310147/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[152, 168, 14, 182, 117, 193, 12],⟨areaIndex (0,7,8),true,(50431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 14, 5, 182, 197, 192, 22],⟨areaIndex (0,5,8),true,(125021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[153, 8, 4, 183, 153],⟨areaIndex (1,8,9),false,(254639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[154, 9, 5, 184, 154],⟨areaIndex (4,8,9),false,(59919/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 167, 176, 177, 182, 148],⟨areaIndex (3,5,8),true,(13017/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 167, 170, 18, 24, 8, 189],⟨areaIndex (1,2,7),true,(69853/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 168],⟨areaIndex (0,4,9),true,(87589/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(87589/125000)⟩, ⟨areaIndex (1,2,7),true,(69853/500000)⟩, ⟨areaIndex (3,5,8),true,(13017/100000)⟩,
   ⟨areaIndex (4,8,9),false,(59919/100000)⟩, ⟨areaIndex (1,8,9),false,(254639/500000)⟩, ⟨areaIndex (0,5,8),true,(125021/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(50431/500000)⟩, ⟨areaIndex (2,5,7),false,(310147/500000)⟩, ⟨areaIndex (1,4,7),false,(13111/20000)⟩,
   ⟨areaIndex (1,8,9),true,(40423/200000)⟩, ⟨areaIndex (1,2,8),true,(150573/1000000)⟩, ⟨areaIndex (1,7,8),true,(1531/12500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[11, 169],⟨areaIndex (1,4,9),true,(72233/100000)⟩⟩, .regular ⟨.polynomial 23,[6, 7, 171],⟨areaIndex (0,5,7),true,(318883/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 191, 186],⟨areaIndex (1,2,3),true,(162853/500000)⟩⟩, .regular ⟨.polynomial 25,[13, 191, 185],⟨areaIndex (1,2,4),true,(336573/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[210, 3, 208, 195, 167],⟨areaIndex (0,1,9),true,(397/4000)⟩⟩, .regular ⟨.polynomial 5,[209, 18, 5, 193, 163],⟨areaIndex (0,4,8),true,(107381/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[24, 19, 194, 180, 10],⟨areaIndex (3,4,8),true,(133329/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 176, 26, 179, 10],⟨areaIndex (0,7,9),true,(8199/62500)⟩⟩,
   .regular ⟨.polynomial 10,[7, 177, 17, 180, 11],⟨areaIndex (1,7,9),true,(71741/500000)⟩⟩, .regular ⟨.polynomial 28,[178, 24, 22, 198, 181, 27, 168],⟨areaIndex (4,7,8),true,(53183/500000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 9, 179, 214, 2, 198, 18],⟨areaIndex (0,8,9),true,(144741/1000000)⟩⟩, .regular ⟨.polynomial 13,[216, 24, 211, 10, 135, 187, 176],⟨areaIndex (1,3,8),true,(7191/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(7191/50000)⟩, ⟨areaIndex (0,8,9),true,(144741/1000000)⟩, ⟨areaIndex (4,7,8),true,(53183/500000)⟩,
   ⟨areaIndex (1,7,9),true,(71741/500000)⟩, ⟨areaIndex (0,7,9),true,(8199/62500)⟩, ⟨areaIndex (3,4,8),true,(133329/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(107381/1000000)⟩, ⟨areaIndex (0,1,9),true,(397/4000)⟩, ⟨areaIndex (1,2,4),true,(336573/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(162853/500000)⟩, ⟨areaIndex (0,5,7),true,(318883/1000000)⟩, ⟨areaIndex (1,4,9),true,(72233/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[6, 18, 2],⟨areaIndex (0,4,7),true,(314609/1000000)⟩⟩, .regular ⟨.polynomial 29,[178, 5, 185],⟨areaIndex (0,4,7),false,(655953/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 202, 7],⟨areaIndex (1,3,4),true,(370149/1000000)⟩⟩, .regular ⟨.polynomial 18,[203, 26, 5],⟨areaIndex (1,4,7),true,(160923/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 188, 185],⟨areaIndex (4,8,9),true,(146183/500000)⟩⟩, .regular ⟨.polynomial 32,[14],⟨areaIndex (1,2,5),true,(162853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[186, 11, 12, 218, 143, 207, 2],⟨areaIndex (1,7,8),true,(15319/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[186, 21, 24, 219, 225, 16, 1],⟨areaIndex (1,2,8),true,(37661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[6, 10, 26, 14, 15, 19, 11],⟨areaIndex (1,8,9),true,(101149/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[186, 193, 13, 8, 225, 179],⟨areaIndex (1,4,7),false,(40959/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[186, 206, 211, 23, 4, 158],⟨areaIndex (2,5,7),false,(155067/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[182, 198, 14, 212, 147, 223, 12],⟨areaIndex (0,7,8),true,(20179/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(20179/200000)⟩, ⟨areaIndex (2,5,7),false,(155067/250000)⟩, ⟨areaIndex (1,4,7),false,(40959/62500)⟩,
   ⟨areaIndex (1,8,9),true,(101149/500000)⟩, ⟨areaIndex (1,2,8),true,(37661/250000)⟩, ⟨areaIndex (1,7,8),true,(15319/125000)⟩,
   ⟨areaIndex (1,2,5),true,(162853/500000)⟩, ⟨areaIndex (4,8,9),true,(146183/500000)⟩, ⟨areaIndex (1,4,7),true,(160923/500000)⟩,
   ⟨areaIndex (1,3,4),true,(370149/1000000)⟩, ⟨areaIndex (0,4,7),false,(655953/1000000)⟩, ⟨areaIndex (0,4,7),true,(314609/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 14, 5, 212, 227, 222, 22],⟨areaIndex (0,5,8),true,(25011/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[183, 8, 4, 213, 183],⟨areaIndex (1,8,9),false,(508939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[184, 9, 5, 214, 184],⟨areaIndex (4,8,9),false,(599007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 197, 206, 207, 212, 178],⟨areaIndex (3,5,8),true,(5207/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 197, 200, 18, 24, 8, 219],⟨areaIndex (1,2,7),true,(69883/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 198],⟨areaIndex (0,4,9),true,(140149/200000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 199],⟨areaIndex (1,4,9),true,(361201/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 7, 201],⟨areaIndex (0,5,7),true,(6379/20000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 221, 216],⟨areaIndex (1,2,3),true,(162883/500000)⟩⟩, .regular ⟨.polynomial 25,[13, 221, 215],⟨areaIndex (1,2,4),true,(84161/250000)⟩⟩,
   .regular ⟨.polynomial 3,[240, 3, 238, 225, 197],⟨areaIndex (0,1,9),true,(49629/500000)⟩⟩, .regular ⟨.polynomial 5,[239, 18, 5, 223, 193],⟨areaIndex (0,4,8),true,(4297/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(4297/40000)⟩, ⟨areaIndex (0,1,9),true,(49629/500000)⟩, ⟨areaIndex (1,2,4),true,(84161/250000)⟩,
   ⟨areaIndex (1,2,3),true,(162883/500000)⟩, ⟨areaIndex (0,5,7),true,(6379/20000)⟩, ⟨areaIndex (1,4,9),true,(361201/500000)⟩,
   ⟨areaIndex (0,4,9),true,(140149/200000)⟩, ⟨areaIndex (1,2,7),true,(69883/500000)⟩, ⟨areaIndex (3,5,8),true,(5207/40000)⟩,
   ⟨areaIndex (4,8,9),false,(599007/1000000)⟩, ⟨areaIndex (1,8,9),false,(508939/1000000)⟩, ⟨areaIndex (0,5,8),true,(25011/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[24, 19, 224, 210, 10],⟨areaIndex (3,4,8),true,(133601/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 206, 26, 209, 10],⟨areaIndex (0,7,9),true,(131267/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 207, 17, 210, 11],⟨areaIndex (1,7,9),true,(71783/500000)⟩⟩, .regular ⟨.polynomial 28,[208, 24, 22, 228, 211, 27, 198],⟨areaIndex (4,7,8),true,(106527/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 9, 209, 244, 2, 228, 18],⟨areaIndex (0,8,9),true,(72423/500000)⟩⟩, .regular ⟨.polynomial 13,[246, 24, 241, 10, 165, 217, 206],⟨areaIndex (1,3,8),true,(71947/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 18, 2],⟨areaIndex (0,4,7),true,(314847/1000000)⟩⟩, .regular ⟨.polynomial 29,[208, 5, 215],⟨areaIndex (0,4,7),false,(65587/100000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 232, 7],⟨areaIndex (1,3,4),true,(74099/200000)⟩⟩, .regular ⟨.polynomial 18,[233, 26, 5],⟨areaIndex (1,4,7),true,(322079/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 218, 215],⟨areaIndex (4,8,9),true,(292527/1000000)⟩⟩, .regular ⟨.polynomial 32,[14],⟨areaIndex (1,2,5),true,(162883/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(162883/500000)⟩, ⟨areaIndex (4,8,9),true,(292527/1000000)⟩, ⟨areaIndex (1,4,7),true,(322079/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(74099/200000)⟩, ⟨areaIndex (0,4,7),false,(65587/100000)⟩, ⟨areaIndex (0,4,7),true,(314847/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(71947/500000)⟩, ⟨areaIndex (0,8,9),true,(72423/500000)⟩, ⟨areaIndex (4,7,8),true,(106527/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(71783/500000)⟩, ⟨areaIndex (0,7,9),true,(131267/1000000)⟩, ⟨areaIndex (3,4,8),true,(133601/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[216, 11, 12, 248, 173, 237, 2],⟨areaIndex (1,7,8),true,(61293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[216, 21, 24, 249, 255, 16, 1],⟨areaIndex (1,2,8),true,(37667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[6, 10, 26, 14, 15, 19, 11],⟨areaIndex (1,8,9),true,(1619/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[216, 223, 13, 8, 255, 209],⟨areaIndex (1,4,7),false,(32763/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[216, 236, 241, 23, 4, 188],⟨areaIndex (2,5,7),false,(31013/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[212, 228, 14, 242, 177, 253, 12],⟨areaIndex (0,7,8),true,(100909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 14, 5, 242, 257, 252, 22],⟨areaIndex (0,5,8),true,(31267/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[213, 8, 4, 243, 213],⟨areaIndex (1,8,9),false,(254389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[214, 9, 5, 244, 214],⟨areaIndex (4,8,9),false,(59893/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 227, 236, 237, 242, 208],⟨areaIndex (3,5,8),true,(130177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 227, 230, 18, 24, 8, 249],⟨areaIndex (1,2,7),true,(69893/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 228],⟨areaIndex (0,4,9),true,(700759/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(700759/1000000)⟩, ⟨areaIndex (1,2,7),true,(69893/500000)⟩, ⟨areaIndex (3,5,8),true,(130177/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(59893/100000)⟩, ⟨areaIndex (1,8,9),false,(254389/500000)⟩, ⟨areaIndex (0,5,8),true,(31267/250000)⟩,
   ⟨areaIndex (0,7,8),true,(100909/1000000)⟩, ⟨areaIndex (2,5,7),false,(31013/50000)⟩, ⟨areaIndex (1,4,7),false,(32763/50000)⟩,
   ⟨areaIndex (1,8,9),true,(1619/8000)⟩, ⟨areaIndex (1,2,8),true,(37667/250000)⟩, ⟨areaIndex (1,7,8),true,(61293/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[11, 229],⟨areaIndex (1,4,9),true,(180609/250000)⟩⟩, .regular ⟨.polynomial 23,[6, 7, 231],⟨areaIndex (0,5,7),true,(318977/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 251, 246],⟨areaIndex (1,2,3),true,(162893/500000)⟩⟩, .regular ⟨.polynomial 25,[13, 251, 245],⟨areaIndex (1,2,4),true,(84167/250000)⟩⟩,
   .regular ⟨.polynomial 3,[270, 3, 268, 255, 227],⟨areaIndex (0,1,9),true,(49631/500000)⟩⟩, .regular ⟨.polynomial 5,[269, 18, 5, 253, 223],⟨areaIndex (0,4,8),true,(21489/200000)⟩⟩,
   .regular ⟨.polynomial 27,[24, 19, 254, 240, 10],⟨areaIndex (3,4,8),true,(133731/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 236, 26, 239, 10],⟨areaIndex (0,7,9),true,(65651/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 237, 17, 240, 11],⟨areaIndex (1,7,9),true,(143601/1000000)⟩⟩, .regular ⟨.polynomial 28,[238, 24, 22, 258, 241, 27, 228],⟨areaIndex (4,7,8),true,(26651/250000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 9, 239, 274, 2, 258, 18],⟨areaIndex (0,8,9),true,(14489/100000)⟩⟩, .regular ⟨.polynomial 13,[276, 24, 271, 10, 195, 247, 236],⟨areaIndex (1,3,8),true,(143929/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(143929/1000000)⟩, ⟨areaIndex (0,8,9),true,(14489/100000)⟩, ⟨areaIndex (4,7,8),true,(26651/250000)⟩,
   ⟨areaIndex (1,7,9),true,(143601/1000000)⟩, ⟨areaIndex (0,7,9),true,(65651/500000)⟩, ⟨areaIndex (3,4,8),true,(133731/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(21489/200000)⟩, ⟨areaIndex (0,1,9),true,(49631/500000)⟩, ⟨areaIndex (1,2,4),true,(84167/250000)⟩,
   ⟨areaIndex (1,2,3),true,(162893/500000)⟩, ⟨areaIndex (0,5,7),true,(318977/1000000)⟩, ⟨areaIndex (1,4,9),true,(180609/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[6, 18, 2],⟨areaIndex (0,4,7),true,(157479/500000)⟩⟩, .regular ⟨.polynomial 29,[238, 5, 245],⟨areaIndex (0,4,7),false,(131167/200000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 262, 7],⟨areaIndex (1,3,4),true,(18533/50000)⟩⟩, .regular ⟨.polynomial 18,[263, 26, 5],⟨areaIndex (1,4,7),true,(32219/100000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 248, 245],⟨areaIndex (4,8,9),true,(73151/250000)⟩⟩, .regular ⟨.polynomial 32,[14],⟨areaIndex (1,2,5),true,(162893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[246, 11, 12, 278, 203, 267, 2],⟨areaIndex (1,7,8),true,(122603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[246, 21, 24, 279, 285, 16, 1],⟨areaIndex (1,2,8),true,(37669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[6, 10, 26, 14, 15, 19, 11],⟨areaIndex (1,8,9),true,(202409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[246, 253, 13, 8, 285, 239],⟨areaIndex (1,4,7),false,(81903/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[246, 266, 271, 23, 4, 218],⟨areaIndex (2,5,7),false,(620257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[242, 258, 14, 272, 207, 283, 12],⟨areaIndex (0,7,8),true,(20183/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(20183/200000)⟩, ⟨areaIndex (2,5,7),false,(620257/1000000)⟩, ⟨areaIndex (1,4,7),false,(81903/125000)⟩,
   ⟨areaIndex (1,8,9),true,(202409/1000000)⟩, ⟨areaIndex (1,2,8),true,(37669/250000)⟩, ⟨areaIndex (1,7,8),true,(122603/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(162893/500000)⟩, ⟨areaIndex (4,8,9),true,(73151/250000)⟩, ⟨areaIndex (1,4,7),true,(32219/100000)⟩,
   ⟨areaIndex (1,3,4),true,(18533/50000)⟩, ⟨areaIndex (0,4,7),false,(131167/200000)⟩, ⟨areaIndex (0,4,7),true,(157479/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 14, 5, 272, 287, 282, 22],⟨areaIndex (0,5,8),true,(62537/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[243, 8, 4, 273, 243],⟨areaIndex (1,8,9),false,(508701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[244, 9, 5, 274, 244],⟨areaIndex (4,8,9),false,(37431/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 257, 266, 267, 272, 238],⟨areaIndex (3,5,8),true,(65089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 257, 260, 18, 24, 8, 279],⟨areaIndex (1,2,7),true,(69897/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 258],⟨areaIndex (0,4,9),true,(140153/200000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 259],⟨areaIndex (1,4,9),true,(722453/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 7, 261],⟨areaIndex (0,5,7),true,(318989/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 281, 276],⟨areaIndex (1,2,3),true,(162897/500000)⟩⟩, .regular ⟨.polynomial 25,[13, 281, 275],⟨areaIndex (1,2,4),true,(84169/250000)⟩⟩,
   .regular ⟨.polynomial 3,[300, 3, 298, 285, 257],⟨areaIndex (0,1,9),true,(1551/15625)⟩⟩, .regular ⟨.polynomial 5,[299, 18, 5, 283, 253],⟨areaIndex (0,4,8),true,(21491/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(21491/200000)⟩, ⟨areaIndex (0,1,9),true,(1551/15625)⟩, ⟨areaIndex (1,2,4),true,(84169/250000)⟩,
   ⟨areaIndex (1,2,3),true,(162897/500000)⟩, ⟨areaIndex (0,5,7),true,(318989/1000000)⟩, ⟨areaIndex (1,4,9),true,(722453/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(140153/200000)⟩, ⟨areaIndex (1,2,7),true,(69897/500000)⟩, ⟨areaIndex (3,5,8),true,(65089/500000)⟩,
   ⟨areaIndex (4,8,9),false,(37431/62500)⟩, ⟨areaIndex (1,8,9),false,(508701/1000000)⟩, ⟨areaIndex (0,5,8),true,(62537/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[24, 19, 284, 270, 10],⟨areaIndex (3,4,8),true,(66897/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 266, 26, 269, 10],⟨areaIndex (0,7,9),true,(65659/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 267, 17, 270, 11],⟨areaIndex (1,7,9),true,(143617/1000000)⟩⟩, .regular ⟨.polynomial 28,[268, 24, 22, 288, 271, 27, 258],⟨areaIndex (4,7,8),true,(106641/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 9, 269, 304, 2, 288, 18],⟨areaIndex (0,8,9),true,(14491/100000)⟩⟩, .regular ⟨.polynomial 13,[306, 24, 301, 10, 225, 277, 266],⟨areaIndex (1,3,8),true,(28789/200000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 18, 2],⟨areaIndex (0,4,7),true,(315011/1000000)⟩⟩, .regular ⟨.polynomial 29,[268, 5, 275],⟨areaIndex (0,4,7),false,(655819/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 292, 7],⟨areaIndex (1,3,4),true,(370739/1000000)⟩⟩, .regular ⟨.polynomial 18,[293, 26, 5],⟨areaIndex (1,4,7),true,(80561/250000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 278, 275],⟨areaIndex (4,8,9),true,(292641/1000000)⟩⟩, .regular ⟨.polynomial 32,[14],⟨areaIndex (1,2,5),true,(162897/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(162897/500000)⟩, ⟨areaIndex (4,8,9),true,(292641/1000000)⟩, ⟨areaIndex (1,4,7),true,(80561/250000)⟩,
   ⟨areaIndex (1,3,4),true,(370739/1000000)⟩, ⟨areaIndex (0,4,7),false,(655819/1000000)⟩, ⟨areaIndex (0,4,7),true,(315011/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(28789/200000)⟩, ⟨areaIndex (0,8,9),true,(14491/100000)⟩, ⟨areaIndex (4,7,8),true,(106641/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(143617/1000000)⟩, ⟨areaIndex (0,7,9),true,(65659/500000)⟩, ⟨areaIndex (3,4,8),true,(66897/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[276, 11, 12, 308, 233, 297, 2],⟨areaIndex (1,7,8),true,(122611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[276, 21, 24, 309, 315, 16, 1],⟨areaIndex (1,2,8),true,(3767/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[6, 10, 26, 14, 15, 19, 11],⟨areaIndex (1,8,9),true,(8097/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[276, 283, 13, 8, 315, 269],⟨areaIndex (1,4,7),false,(81901/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[271, 287, 13, 301, 236, 312, 11],⟨areaIndex (0,7,8),true,(100917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 13, 4, 301, 316, 311, 21],⟨areaIndex (0,5,8),true,(31269/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[272, 7, 3, 302, 272],⟨areaIndex (4,8,9),false,(3743/6250)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 284, 287, 15, 21, 5, 306],⟨areaIndex (1,2,7),true,(139797/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 285],⟨areaIndex (0,4,9),true,(700767/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 286],⟨areaIndex (1,4,9),true,(722461/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 5, 288],⟨areaIndex (0,5,7),true,(318993/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 308, 303],⟨areaIndex (1,2,3),true,(325797/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(325797/1000000)⟩, ⟨areaIndex (0,5,7),true,(318993/1000000)⟩, ⟨areaIndex (1,4,9),true,(722461/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(700767/1000000)⟩, ⟨areaIndex (1,2,7),true,(139797/1000000)⟩, ⟨areaIndex (4,8,9),false,(3743/6250)⟩,
   ⟨areaIndex (0,5,8),true,(31269/250000)⟩, ⟨areaIndex (0,7,8),true,(100917/1000000)⟩, ⟨areaIndex (1,4,7),false,(81901/125000)⟩,
   ⟨areaIndex (1,8,9),true,(8097/40000)⟩, ⟨areaIndex (1,2,8),true,(3767/25000)⟩, ⟨areaIndex (1,7,8),true,(122611/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 25,[10, 308, 302],⟨areaIndex (1,2,4),true,(8417/25000)⟩⟩, .regular ⟨.polynomial 3,[327, 3, 325, 312, 284],⟨areaIndex (0,1,9),true,(19853/200000)⟩⟩,
   .regular ⟨.polynomial 5,[326, 15, 5, 310, 280],⟨areaIndex (0,4,8),true,(5373/50000)⟩⟩, .regular ⟨.polynomial 9,[6, 292, 22, 295, 8],⟨areaIndex (0,7,9),true,(5253/40000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 293, 13, 296, 9],⟨areaIndex (1,7,9),true,(1149/8000)⟩⟩, .regular ⟨.polynomial 28,[294, 20, 18, 314, 297, 23, 284],⟨areaIndex (4,7,8),true,(53329/500000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 8, 295, 330, 2, 314, 14],⟨areaIndex (0,8,9),true,(72459/500000)⟩⟩, .regular ⟨.polynomial 29,[292, 3, 299],⟨areaIndex (0,4,7),false,(163953/250000)⟩⟩,
   .regular ⟨.polynomial 17,[317, 3, 303],⟨areaIndex (1,3,9),true,(2637/8000)⟩⟩, .regular ⟨.polynomial 30,[3, 301, 298],⟨areaIndex (4,8,9),true,(146329/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10],⟨areaIndex (1,2,5),true,(325797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[298, 43, 17, 331, 337, 11, 0],⟨areaIndex (1,2,8),true,(150681/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(150681/1000000)⟩, ⟨areaIndex (1,2,5),true,(325797/1000000)⟩, ⟨areaIndex (4,8,9),true,(146329/500000)⟩,
   ⟨areaIndex (1,3,9),true,(2637/8000)⟩, ⟨areaIndex (0,4,7),false,(163953/250000)⟩, ⟨areaIndex (0,8,9),true,(72459/500000)⟩,
   ⟨areaIndex (4,7,8),true,(53329/500000)⟩, ⟨areaIndex (1,7,9),true,(1149/8000)⟩, ⟨areaIndex (0,7,9),true,(5253/40000)⟩,
   ⟨areaIndex (0,4,8),true,(5373/50000)⟩, ⟨areaIndex (0,1,9),true,(19853/200000)⟩, ⟨areaIndex (1,2,4),true,(8417/25000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[4, 6, 19, 9, 10, 14, 7],⟨areaIndex (1,8,9),true,(202431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[291, 3, 0, 321, 291],⟨areaIndex (4,8,9),false,(299437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[0, 303, 306, 8, 17, 7],⟨areaIndex (0,7,9),true,(131327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 304, 307, 9, 14, 3, 326],⟨areaIndex (1,2,7),true,(69899/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(69899/500000)⟩, ⟨areaIndex (0,7,9),true,(131327/1000000)⟩, ⟨areaIndex (4,8,9),false,(299437/500000)⟩,
   ⟨areaIndex (1,8,9),true,(202431/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(318993/1000000)⟩, ⟨areaIndex (0,7,9),true,(131327/1000000)⟩, ⟨areaIndex (1,2,3),true,(325797/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(69899/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(2637/8000)⟩,
   ⟨areaIndex (1,4,9),true,(722461/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmpStage0
