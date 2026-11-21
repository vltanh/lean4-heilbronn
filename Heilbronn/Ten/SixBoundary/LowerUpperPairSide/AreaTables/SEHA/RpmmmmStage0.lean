module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,8,9) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(157292265657/200000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(37522456427/200000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (157292265657/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (881585595239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (37522456427/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 2 4 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 3 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 4 0 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 0 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 7 0 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 0 5 2 3 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 8 0 3 4 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,3,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,3,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,3,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 4 3 5 7 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 1 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,3,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,5,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,3,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation55 : Relation := .fan (0,3,8) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,5,7) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .six 0 8 1 2 3 4

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 5 7 0 2 4 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 37, 18],⟨areaIndex (0,4,7),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 35, 18],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 39, 18],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[48, 28, 43, 35, 11],⟨areaIndex (1,2,4),true,(46501/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 27, 34, 29, 4],⟨areaIndex (1,2,3),true,(93063/1000000)⟩⟩, .regular ⟨.polynomial 5,[46, 23, 42, 30, 12],⟨areaIndex (2,3,7),true,(20247/200000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 21, 42, 25, 12],⟨areaIndex (3,4,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 7,[46, 21, 44, 0, 5],⟨areaIndex (3,4,7),true,(27949/250000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 22, 45, 23, 6],⟨areaIndex (3,5,7),true,(5521/50000)⟩⟩, .regular ⟨.polynomial 9,[49, 2, 48, 30, 11],⟨areaIndex (0,4,8),true,(12051/125000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 34, 48, 41, 14],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 11,[33, 47, 22, 52, 32, 49, 18],⟨areaIndex (2,5,8),true,(16997/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(16997/125000)⟩, ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (0,4,8),true,(12051/125000)⟩,
   ⟨areaIndex (3,5,7),true,(5521/50000)⟩, ⟨areaIndex (3,4,7),true,(27949/250000)⟩, ⟨areaIndex (3,4,8),true,(25703/250000)⟩,
   ⟨areaIndex (2,3,7),true,(20247/200000)⟩, ⟨areaIndex (1,2,3),true,(93063/1000000)⟩, ⟨areaIndex (1,2,4),true,(46501/500000)⟩,
   ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩, ⟨areaIndex (0,4,7),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 2, 21, 51, 26, 47, 11],⟨areaIndex (3,5,8),true,(1581/12500)⟩⟩, .regular ⟨.polynomial 13,[51, 34, 0, 53, 49, 35, 15],⟨areaIndex (0,5,8),true,(33857/250000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 53, 47, 33, 0, 6, 11],⟨areaIndex (3,4,8),true,(127253/1000000)⟩⟩, .regular ⟨.polynomial 15,[56, 26, 53, 36, 4, 0, 16],⟨areaIndex (0,4,8),true,(26549/250000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 25, 0, 7, 52, 28, 13],⟨areaIndex (3,4,8),true,(29451/200000)⟩⟩, .regular ⟨.polynomial 17,[24, 1, 0],⟨areaIndex (0,3,8),false,(59539/100000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 55, 9],⟨areaIndex (0,5,7),false,(676717/1000000)⟩⟩, .regular ⟨.polynomial 19,[3, 52, 29],⟨areaIndex (0,4,7),true,(73049/250000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 40, 34],⟨areaIndex (2,3,8),true,(57447/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 41, 30],⟨areaIndex (2,5,7),true,(40247/125000)⟩⟩,
   .regular ⟨.polynomial 22,[61],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 23,[18],⟨areaIndex (1,2,5),true,(93063/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(93063/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(40247/125000)⟩,
   ⟨areaIndex (2,3,8),true,(57447/200000)⟩, ⟨areaIndex (0,4,7),true,(73049/250000)⟩, ⟨areaIndex (0,5,7),false,(676717/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(59539/100000)⟩, ⟨areaIndex (3,4,8),true,(29451/200000)⟩, ⟨areaIndex (0,4,8),true,(26549/250000)⟩,
   ⟨areaIndex (3,4,8),true,(127253/1000000)⟩, ⟨areaIndex (0,5,8),true,(33857/250000)⟩, ⟨areaIndex (3,5,8),true,(1581/12500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[32, 17, 5, 62, 69, 54],⟨areaIndex (1,3,7),true,(95943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[33, 18, 6, 63, 67, 51],⟨areaIndex (2,3,7),true,(106329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[9, 41, 60, 64, 66, 10],⟨areaIndex (3,4,7),true,(32851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[10, 42, 61, 65, 66, 15],⟨areaIndex (3,5,7),true,(128159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[10, 38, 62, 15, 68, 48, 1],⟨areaIndex (3,4,8),true,(183279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[32, 0, 51, 9, 71, 37],⟨areaIndex (0,3,8),false,(530657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[33, 1, 52, 10, 20, 69, 66],⟨areaIndex (0,5,8),true,(82577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[34, 2, 53, 11, 8, 60, 59],⟨areaIndex (1,5,8),true,(161507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[35, 3, 54, 12, 35],⟨areaIndex (2,3,8),false,(29663/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[9, 5, 12, 7, 9],⟨areaIndex (2,5,7),false,(10508/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, false⟩,[1, 49, 55, 8, 60, 5],⟨areaIndex (3,4,7),true,(3541/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(3541/25000)⟩, ⟨areaIndex (2,5,7),false,(10508/15625)⟩, ⟨areaIndex (2,3,8),false,(29663/50000)⟩,
   ⟨areaIndex (1,5,8),true,(161507/1000000)⟩, ⟨areaIndex (0,5,8),true,(82577/500000)⟩, ⟨areaIndex (0,3,8),false,(530657/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(183279/1000000)⟩, ⟨areaIndex (3,5,7),true,(128159/1000000)⟩, ⟨areaIndex (3,4,7),true,(32851/250000)⟩,
   ⟨areaIndex (2,3,7),true,(106329/1000000)⟩, ⟨areaIndex (1,3,7),true,(95943/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 45, 56, 24, 61, 55, 0],⟨areaIndex (3,4,8),true,(37189/200000)⟩⟩, .regular ⟨.polynomial 0,[44, 74, 1],⟨areaIndex (0,4,7),false,(614201/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[44, 74, 6],⟨areaIndex (3,5,8),false,(435983/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 65, 53],⟨areaIndex (1,3,8),true,(281943/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 60, 54],⟨areaIndex (2,3,8),true,(292329/1000000)⟩⟩, .regular ⟨.polynomial 28,[86, 80, 84, 82, 18],⟨areaIndex (0,2,4),true,(290369/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[87, 80, 84, 83, 19],⟨areaIndex (0,2,5),true,(280827/1000000)⟩⟩, .regular ⟨.polynomial 30,[88, 72, 86, 38, 20],⟨areaIndex (1,2,4),true,(121533/500000)⟩⟩,
   .regular ⟨.polynomial 31,[89, 72, 86, 39, 21],⟨areaIndex (1,2,5),true,(47841/200000)⟩⟩, .regular ⟨.polynomial 4,[1, 68, 75, 70, 45],⟨areaIndex (1,2,3),true,(110809/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[87, 10, 83, 71, 53],⟨areaIndex (2,3,7),true,(7151/62500)⟩⟩, .regular ⟨.polynomial 7,[86, 61, 84, 10, 16],⟨areaIndex (3,4,7),true,(77107/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(77107/500000)⟩, ⟨areaIndex (2,3,7),true,(7151/62500)⟩, ⟨areaIndex (1,2,3),true,(110809/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(47841/200000)⟩, ⟨areaIndex (1,2,4),true,(121533/500000)⟩, ⟨areaIndex (0,2,5),true,(280827/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(290369/1000000)⟩, ⟨areaIndex (2,3,8),true,(292329/1000000)⟩, ⟨areaIndex (1,3,8),true,(281943/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(435983/1000000)⟩, ⟨areaIndex (0,4,7),false,(614201/1000000)⟩, ⟨areaIndex (3,4,8),true,(37189/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[86, 62, 85, 35, 17],⟨areaIndex (3,5,7),true,(8987/62500)⟩⟩, .regular ⟨.polynomial 32,[7, 68, 84, 74, 56],⟨areaIndex (2,4,5),true,(13481/125000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 13, 89, 71, 52],⟨areaIndex (0,4,8),true,(136319/1000000)⟩⟩, .regular ⟨.polynomial 33,[87, 60, 19, 65, 12],⟨areaIndex (0,7,8),true,(47371/500000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 61, 19, 66, 13],⟨areaIndex (1,7,8),true,(1478/15625)⟩⟩, .regular ⟨.polynomial 11,[3, 89, 64, 94, 74, 91, 60],⟨areaIndex (2,5,8),true,(136683/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 3, 63, 93, 68, 89, 16],⟨areaIndex (3,5,8),true,(75539/500000)⟩⟩, .regular ⟨.polynomial 35,[18, 12, 76, 93, 14, 90, 57],⟨areaIndex (0,5,8),true,(20693/125000)⟩⟩,
   .regular ⟨.polynomial 15,[97, 67, 94, 77, 13, 19, 31],⟨areaIndex (0,4,8),true,(152317/1000000)⟩⟩, .regular ⟨.polynomial 36,[96, 66, 76, 5, 92, 71, 63],⟨areaIndex (4,7,8),true,(93169/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[65, 1, 21],⟨areaIndex (0,3,8),false,(510579/1000000)⟩⟩, .regular ⟨.polynomial 37,[96, 7, 73],⟨areaIndex (0,3,8),true,(140371/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(140371/500000)⟩, ⟨areaIndex (0,3,8),false,(510579/1000000)⟩, ⟨areaIndex (4,7,8),true,(93169/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(152317/1000000)⟩, ⟨areaIndex (0,5,8),true,(20693/125000)⟩, ⟨areaIndex (3,5,8),true,(75539/500000)⟩,
   ⟨areaIndex (2,5,8),true,(136683/1000000)⟩, ⟨areaIndex (1,7,8),true,(1478/15625)⟩, ⟨areaIndex (0,7,8),true,(47371/500000)⟩,
   ⟨areaIndex (0,4,8),true,(136319/1000000)⟩, ⟨areaIndex (2,4,5),true,(13481/125000)⟩, ⟨areaIndex (3,5,7),true,(8987/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[3, 8, 2],⟨areaIndex (0,4,7),true,(85057/250000)⟩⟩, .regular ⟨.polynomial 20,[14, 81, 75],⟨areaIndex (2,3,8),true,(4694/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[69, 14, 1, 99, 106, 91],⟨areaIndex (1,3,7),true,(103497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[70, 15, 2, 100, 104, 88],⟨areaIndex (2,3,7),true,(117823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[70, 9, 8, 4, 70],⟨areaIndex (0,5,8),false,(448317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[71, 10, 9, 5, 22, 40],⟨areaIndex (2,5,8),false,(103449/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[7, 80, 14, 103, 72, 1],⟨areaIndex (0,5,7),false,(64117/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[8, 81, 15, 104, 24, 42, 1],⟨areaIndex (2,5,7),false,(600807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[9, 82, 16, 105, 107, 31],⟨areaIndex (3,4,7),true,(80139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 78, 17, 13, 108, 88, 0],⟨areaIndex (3,4,8),true,(197543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[72, 0, 91, 8, 27, 108, 105],⟨areaIndex (0,5,8),true,(199949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[73, 1, 92, 9, 26, 99, 98],⟨areaIndex (1,5,8),true,(198947/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(198947/1000000)⟩, ⟨areaIndex (0,5,8),true,(199949/1000000)⟩, ⟨areaIndex (3,4,8),true,(197543/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(80139/500000)⟩, ⟨areaIndex (2,5,7),false,(600807/1000000)⟩, ⟨areaIndex (0,5,7),false,(64117/100000)⟩,
   ⟨areaIndex (2,5,8),false,(103449/250000)⟩, ⟨areaIndex (0,5,8),false,(448317/1000000)⟩, ⟨areaIndex (2,3,7),true,(117823/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(103497/1000000)⟩, ⟨areaIndex (2,3,8),true,(4694/15625)⟩, ⟨areaIndex (0,4,7),true,(85057/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 81, 92, 18, 97, 91, 3],⟨areaIndex (3,4,8),true,(40267/200000)⟩⟩, .regular ⟨.polynomial 0,[80, 110, 4],⟨areaIndex (0,4,7),false,(595563/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[81, 17, 1],⟨areaIndex (0,3,8),false,(495189/1000000)⟩⟩, .regular ⟨.polynomial 25,[81, 15, 4],⟨areaIndex (3,5,8),false,(199723/500000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 23, 90],⟨areaIndex (1,3,8),true,(291089/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 97, 91],⟨areaIndex (2,3,8),true,(303823/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[123, 107, 121, 32, 55],⟨areaIndex (1,2,4),true,(49839/200000)⟩⟩, .regular ⟨.polynomial 31,[124, 107, 121, 33, 56],⟨areaIndex (1,2,5),true,(122299/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 103, 110, 105, 80],⟨areaIndex (1,2,3),true,(111533/1000000)⟩⟩, .regular ⟨.polynomial 5,[122, 12, 118, 106, 88],⟨areaIndex (2,3,7),true,(59733/500000)⟩⟩,
   .regular ⟨.polynomial 7,[121, 96, 119, 9, 7],⟨areaIndex (3,4,7),true,(3363/20000)⟩⟩, .regular ⟨.polynomial 8,[121, 97, 120, 28, 8],⟨areaIndex (3,5,7),true,(158711/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(158711/1000000)⟩, ⟨areaIndex (3,4,7),true,(3363/20000)⟩, ⟨areaIndex (2,3,7),true,(59733/500000)⟩,
   ⟨areaIndex (1,2,3),true,(111533/1000000)⟩, ⟨areaIndex (1,2,5),true,(122299/500000)⟩, ⟨areaIndex (1,2,4),true,(49839/200000)⟩,
   ⟨areaIndex (2,3,8),true,(303823/1000000)⟩, ⟨areaIndex (1,3,8),true,(291089/1000000)⟩, ⟨areaIndex (3,5,8),false,(199723/500000)⟩,
   ⟨areaIndex (0,3,8),false,(495189/1000000)⟩, ⟨areaIndex (0,4,7),false,(595563/1000000)⟩, ⟨areaIndex (3,4,8),true,(40267/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 38,[5, 103, 111, 109, 89],⟨areaIndex (2,4,5),true,(21587/200000)⟩⟩, .regular ⟨.polynomial 33,[25, 94, 14, 99, 9],⟨areaIndex (0,7,8),true,(22383/200000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 95, 14, 100, 10],⟨areaIndex (1,7,8),true,(114091/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 96, 33, 101, 11],⟨areaIndex (2,7,8),true,(102559/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 28, 99, 129, 109, 126, 95],⟨areaIndex (2,5,8),true,(136933/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 32, 98, 128, 103, 124, 15],⟨areaIndex (3,5,8),true,(40871/250000)⟩⟩,
   .regular ⟨.polynomial 15,[131, 101, 128, 111, 47, 17, 65],⟨areaIndex (0,4,8),true,(78541/500000)⟩⟩, .regular ⟨.polynomial 36,[130, 100, 110, 5, 126, 105, 97],⟨areaIndex (4,7,8),true,(11873/125000)⟩⟩,
   .regular ⟨.polynomial 17,[99, 1, 19],⟨areaIndex (0,3,8),false,(61303/125000)⟩⟩, .regular ⟨.polynomial 37,[130, 7, 107],⟨areaIndex (0,3,8),true,(59583/200000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 8, 2],⟨areaIndex (0,4,7),true,(363981/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 7, 109],⟨areaIndex (2,3,8),true,(12601/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(12601/40000)⟩, ⟨areaIndex (0,4,7),true,(363981/1000000)⟩, ⟨areaIndex (0,3,8),true,(59583/200000)⟩,
   ⟨areaIndex (0,3,8),false,(61303/125000)⟩, ⟨areaIndex (4,7,8),true,(11873/125000)⟩, ⟨areaIndex (0,4,8),true,(78541/500000)⟩,
   ⟨areaIndex (3,5,8),true,(40871/250000)⟩, ⟨areaIndex (2,5,8),true,(136933/1000000)⟩, ⟨areaIndex (2,7,8),true,(102559/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(114091/1000000)⟩, ⟨areaIndex (0,7,8),true,(22383/200000)⟩, ⟨areaIndex (2,4,5),true,(21587/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[103, 13, 1, 133, 140, 125],⟨areaIndex (1,3,7),true,(105979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[104, 14, 2, 134, 138, 122],⟨areaIndex (2,3,7),true,(121599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[105, 25, 7, 4, 104, 117],⟨areaIndex (3,5,8),false,(15029/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[105, 9, 28, 5, 105],⟨areaIndex (0,5,8),false,(209369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[106, 10, 29, 6, 57, 75],⟨areaIndex (2,5,8),false,(94839/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[8, 115, 15, 138, 107, 1],⟨areaIndex (0,5,7),false,(31287/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[9, 116, 16, 139, 59, 77, 1],⟨areaIndex (2,5,7),false,(581693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[10, 117, 17, 140, 142, 30],⟨areaIndex (3,4,7),true,(21223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[2, 113, 18, 33, 61, 1],⟨areaIndex (2,5,8),false,(69893/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 114, 19, 34, 144, 124, 1],⟨areaIndex (3,4,8),true,(103429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[108, 0, 127, 10, 63, 144, 141],⟨areaIndex (0,5,8),true,(201961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[109, 1, 128, 11, 27, 135, 134],⟨areaIndex (1,5,8),true,(10083/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(10083/50000)⟩, ⟨areaIndex (0,5,8),true,(201961/1000000)⟩, ⟨areaIndex (3,4,8),true,(103429/500000)⟩,
   ⟨areaIndex (2,5,8),false,(69893/200000)⟩, ⟨areaIndex (3,4,7),true,(21223/125000)⟩, ⟨areaIndex (2,5,7),false,(581693/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(31287/50000)⟩, ⟨areaIndex (2,5,8),false,(94839/250000)⟩, ⟨areaIndex (0,5,8),false,(209369/500000)⟩,
   ⟨areaIndex (3,5,8),false,(15029/40000)⟩, ⟨areaIndex (2,3,7),true,(121599/1000000)⟩, ⟨areaIndex (1,3,7),true,(105979/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 117, 20, 19, 133, 127, 4],⟨areaIndex (3,4,8),true,(103581/500000)⟩⟩, .regular ⟨.polynomial 40,[123, 17],⟨areaIndex (0,3,4),true,(347417/500000)⟩⟩,
   .regular ⟨.polynomial 41,[124, 18],⟨areaIndex (1,3,4),true,(347417/500000)⟩⟩, .regular ⟨.polynomial 42,[125, 19],⟨areaIndex (2,3,4),true,(347417/500000)⟩⟩,
   .regular ⟨.polynomial 0,[119, 149, 8],⟨areaIndex (0,4,7),false,(586057/1000000)⟩⟩, .regular ⟨.polynomial 1,[120, 22, 4],⟨areaIndex (0,3,8),false,(484597/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 27, 128],⟨areaIndex (1,3,8),true,(31307/100000)⟩⟩, .regular ⟨.polynomial 27,[17, 27, 129],⟨areaIndex (2,3,8),true,(158579/500000)⟩⟩,
   .regular ⟨.polynomial 30,[161, 5, 159, 35, 93],⟨areaIndex (1,2,4),true,(249699/1000000)⟩⟩, .regular ⟨.polynomial 31,[162, 145, 159, 36, 94],⟨areaIndex (1,2,5),true,(122409/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 141, 148, 6, 118],⟨areaIndex (1,2,3),true,(27923/250000)⟩⟩, .regular ⟨.polynomial 43,[163, 15, 156, 8, 126],⟨areaIndex (1,3,7),true,(106361/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(106361/1000000)⟩, ⟨areaIndex (1,2,3),true,(27923/250000)⟩, ⟨areaIndex (1,2,5),true,(122409/500000)⟩,
   ⟨areaIndex (1,2,4),true,(249699/1000000)⟩, ⟨areaIndex (2,3,8),true,(158579/500000)⟩, ⟨areaIndex (1,3,8),true,(31307/100000)⟩,
   ⟨areaIndex (0,3,8),false,(484597/1000000)⟩, ⟨areaIndex (0,4,7),false,(586057/1000000)⟩, ⟨areaIndex (2,3,4),true,(347417/500000)⟩,
   ⟨areaIndex (1,3,4),true,(347417/500000)⟩, ⟨areaIndex (0,3,4),true,(347417/500000)⟩, ⟨areaIndex (3,4,8),true,(103581/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[161, 16, 157, 8, 127],⟨areaIndex (2,3,7),true,(122133/1000000)⟩⟩, .regular ⟨.polynomial 7,[11, 135, 158, 12, 7],⟨areaIndex (3,4,7),true,(173103/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[160, 136, 159, 32, 8],⟨areaIndex (3,5,7),true,(164561/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 142, 150, 11, 128],⟨areaIndex (2,4,5),true,(54043/500000)⟩⟩,
   .regular ⟨.polynomial 33,[30, 133, 17, 138, 25],⟨areaIndex (0,7,8),true,(12373/100000)⟩⟩, .regular ⟨.polynomial 34,[10, 134, 17, 139, 26],⟨areaIndex (1,7,8),true,(63703/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 135, 37, 140, 27],⟨areaIndex (2,7,8),true,(112397/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 33, 138, 168, 148, 165, 134],⟨areaIndex (2,5,8),true,(13917/100000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 37, 137, 18, 142, 163, 15],⟨areaIndex (3,5,8),true,(169127/1000000)⟩⟩, .regular ⟨.polynomial 15,[170, 140, 167, 150, 86, 20, 104],⟨areaIndex (0,4,8),true,(79443/500000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 139, 149, 5, 165, 144, 136],⟨areaIndex (4,7,8),true,(301/3125)⟩⟩, .regular ⟨.polynomial 17,[138, 1, 22],⟨areaIndex (0,3,8),false,(482793/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(482793/1000000)⟩, ⟨areaIndex (4,7,8),true,(301/3125)⟩, ⟨areaIndex (0,4,8),true,(79443/500000)⟩,
   ⟨areaIndex (3,5,8),true,(169127/1000000)⟩, ⟨areaIndex (2,5,8),true,(13917/100000)⟩, ⟨areaIndex (2,7,8),true,(112397/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(63703/500000)⟩, ⟨areaIndex (0,7,8),true,(12373/100000)⟩, ⟨areaIndex (2,4,5),true,(54043/500000)⟩,
   ⟨areaIndex (3,5,7),true,(164561/1000000)⟩, ⟨areaIndex (3,4,7),true,(173103/1000000)⟩, ⟨areaIndex (2,3,7),true,(122133/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 37,[169, 7, 146],⟨areaIndex (0,3,8),true,(30973/100000)⟩⟩, .regular ⟨.polynomial 19,[3, 8, 2],⟨areaIndex (0,4,7),true,(47367/125000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 8, 148],⟨areaIndex (1,3,8),true,(326767/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 8, 149],⟨areaIndex (2,3,8),true,(32753/100000)⟩⟩,
   .regular ⟨.polynomial 22,[26],⟨areaIndex (0,1,3),false,(152583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[144, 15, 3, 174, 181, 26],⟨areaIndex (1,3,7),true,(13369/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[145, 16, 4, 175, 179, 26],⟨areaIndex (2,3,7),true,(123033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[146, 30, 9, 6, 145, 158],⟨areaIndex (3,5,8),false,(360309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[146, 11, 33, 7, 146],⟨areaIndex (0,5,8),false,(1254/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[9, 155, 16, 178, 147, 0],⟨areaIndex (0,5,7),false,(154589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[10, 156, 17, 179, 99, 117, 37],⟨areaIndex (2,5,7),false,(570793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[11, 157, 18, 180, 33, 34],⟨areaIndex (3,4,7),true,(139/800)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(139/800)⟩, ⟨areaIndex (2,5,7),false,(570793/1000000)⟩, ⟨areaIndex (0,5,7),false,(154589/250000)⟩,
   ⟨areaIndex (0,5,8),false,(1254/3125)⟩, ⟨areaIndex (3,5,8),false,(360309/1000000)⟩, ⟨areaIndex (2,3,7),true,(123033/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(13369/125000)⟩, ⟨areaIndex (0,1,3),false,(152583/500000)⟩, ⟨areaIndex (2,3,8),true,(32753/100000)⟩,
   ⟨areaIndex (1,3,8),true,(326767/1000000)⟩, ⟨areaIndex (0,4,7),true,(47367/125000)⟩, ⟨areaIndex (0,3,8),true,(30973/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[2, 153, 19, 37, 101, 1],⟨areaIndex (2,5,8),false,(164249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 154, 20, 38, 35, 164, 1],⟨areaIndex (3,4,8),true,(6559/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[148, 0, 167, 10, 103, 184, 181],⟨areaIndex (0,5,8),true,(25327/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[149, 1, 168, 11, 29, 175, 174],⟨areaIndex (1,5,8),true,(202197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 157, 21, 20, 36, 167, 4],⟨areaIndex (3,4,8),true,(42149/200000)⟩⟩, .regular ⟨.polynomial 40,[163, 18],⟨areaIndex (0,3,4),true,(69617/100000)⟩⟩,
   .regular ⟨.polynomial 41,[164, 19],⟨areaIndex (1,3,4),true,(69617/100000)⟩⟩, .regular ⟨.polynomial 42,[165, 20],⟨areaIndex (2,3,4),true,(69617/100000)⟩⟩,
   .regular ⟨.polynomial 0,[159, 189, 8],⟨areaIndex (0,4,7),false,(582091/1000000)⟩⟩, .regular ⟨.polynomial 1,[160, 23, 4],⟨areaIndex (0,3,8),false,(47921/100000)⟩⟩,
   .regular ⟨.polynomial 1,[161, 21, 5],⟨areaIndex (0,4,8),false,(164183/500000)⟩⟩, .regular ⟨.polynomial 45,[20, 7, 26],⟨areaIndex (1,3,5),true,(698091/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(698091/1000000)⟩, ⟨areaIndex (0,4,8),false,(164183/500000)⟩, ⟨areaIndex (0,3,8),false,(47921/100000)⟩,
   ⟨areaIndex (0,4,7),false,(582091/1000000)⟩, ⟨areaIndex (2,3,4),true,(69617/100000)⟩, ⟨areaIndex (1,3,4),true,(69617/100000)⟩,
   ⟨areaIndex (0,3,4),true,(69617/100000)⟩, ⟨areaIndex (3,4,8),true,(42149/200000)⟩, ⟨areaIndex (1,5,8),true,(202197/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(25327/125000)⟩, ⟨areaIndex (3,4,8),true,(6559/31250)⟩, ⟨areaIndex (2,5,8),false,(164249/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[18, 30, 170],⟨areaIndex (1,3,8),true,(163679/500000)⟩⟩, .regular ⟨.polynomial 27,[18, 30, 171],⟨areaIndex (2,3,8),true,(32843/100000)⟩⟩,
   .regular ⟨.polynomial 28,[203, 8, 201, 199, 21],⟨areaIndex (0,2,4),true,(18239/62500)⟩⟩, .regular ⟨.polynomial 29,[204, 197, 201, 200, 22],⟨areaIndex (0,2,5),true,(140797/500000)⟩⟩,
   .regular ⟨.polynomial 30,[205, 9, 203, 41, 23],⟨areaIndex (1,2,4),true,(62711/250000)⟩⟩, .regular ⟨.polynomial 31,[206, 5, 203, 42, 24],⟨areaIndex (1,2,5),true,(246783/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 185, 192, 10, 162],⟨areaIndex (1,2,3),true,(22397/200000)⟩⟩, .regular ⟨.polynomial 43,[207, 19, 200, 12, 170],⟨areaIndex (1,3,7),true,(53607/500000)⟩⟩,
   .regular ⟨.polynomial 5,[205, 20, 201, 12, 171],⟨areaIndex (2,3,7),true,(61677/500000)⟩⟩, .regular ⟨.polynomial 7,[15, 179, 202, 16, 11],⟨areaIndex (3,4,7),true,(44001/250000)⟩⟩,
   .regular ⟨.polynomial 8,[204, 180, 203, 37, 12],⟨areaIndex (3,5,7),true,(83753/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 178, 202, 188, 12],⟨areaIndex (2,4,5),true,(10899/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(10899/100000)⟩, ⟨areaIndex (3,5,7),true,(83753/500000)⟩, ⟨areaIndex (3,4,7),true,(44001/250000)⟩,
   ⟨areaIndex (2,3,7),true,(61677/500000)⟩, ⟨areaIndex (1,3,7),true,(53607/500000)⟩, ⟨areaIndex (1,2,3),true,(22397/200000)⟩,
   ⟨areaIndex (1,2,5),true,(246783/1000000)⟩, ⟨areaIndex (1,2,4),true,(62711/250000)⟩, ⟨areaIndex (0,2,5),true,(140797/500000)⟩,
   ⟨areaIndex (0,2,4),true,(18239/62500)⟩, ⟨areaIndex (2,3,8),true,(32843/100000)⟩, ⟨areaIndex (1,3,8),true,(163679/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[35, 177, 21, 182, 28],⟨areaIndex (0,7,8),true,(66121/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 178, 21, 183, 29],⟨areaIndex (1,7,8),true,(34171/250000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 179, 42, 184, 30],⟨areaIndex (2,7,8),true,(120693/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 38, 182, 212, 192, 209, 178],⟨areaIndex (2,5,8),true,(35251/250000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 42, 181, 22, 186, 207, 19],⟨areaIndex (3,5,8),true,(85903/500000)⟩⟩, .regular ⟨.polynomial 15,[214, 184, 211, 194, 13, 24, 148],⟨areaIndex (0,4,8),true,(160173/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 183, 193, 5, 209, 188, 180],⟨areaIndex (4,7,8),true,(97361/1000000)⟩⟩, .regular ⟨.polynomial 17,[182, 1, 26],⟨areaIndex (0,3,8),false,(477923/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[213, 7, 190],⟨areaIndex (0,3,8),true,(159121/500000)⟩⟩, .regular ⟨.polynomial 19,[3, 8, 2],⟨areaIndex (0,4,7),true,(24361/62500)⟩⟩,
   .regular ⟨.polynomial 47,[21, 30, 5],⟨areaIndex (1,3,5),true,(701361/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 9, 193],⟨areaIndex (1,3,8),true,(168449/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(168449/500000)⟩, ⟨areaIndex (1,3,5),true,(701361/1000000)⟩, ⟨areaIndex (0,4,7),true,(24361/62500)⟩,
   ⟨areaIndex (0,3,8),true,(159121/500000)⟩, ⟨areaIndex (0,3,8),false,(477923/1000000)⟩, ⟨areaIndex (4,7,8),true,(97361/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(160173/1000000)⟩, ⟨areaIndex (3,5,8),true,(85903/500000)⟩, ⟨areaIndex (2,5,8),true,(35251/250000)⟩,
   ⟨areaIndex (2,7,8),true,(120693/1000000)⟩, ⟨areaIndex (1,7,8),true,(34171/250000)⟩, ⟨areaIndex (0,7,8),true,(66121/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[15, 9, 194],⟨areaIndex (2,3,8),true,(337047/1000000)⟩⟩, .regular ⟨.polynomial 22,[31],⟨areaIndex (0,1,3),false,(30383/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[189, 16, 4, 219, 226, 31],⟨areaIndex (1,3,7),true,(21523/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[190, 17, 5, 220, 224, 31],⟨areaIndex (2,3,7),true,(24793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[191, 35, 10, 7, 25, 186],⟨areaIndex (2,4,8),false,(255201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[192, 36, 11, 8, 191, 204],⟨areaIndex (3,5,8),false,(10913/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[192, 13, 39, 9, 192],⟨areaIndex (0,5,8),false,(390089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[11, 201, 18, 224, 193, 0],⟨areaIndex (0,5,7),false,(61351/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[12, 202, 19, 225, 29, 190, 3],⟨areaIndex (2,4,7),false,(262001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[13, 203, 20, 226, 29, 164, 44],⟨areaIndex (2,5,7),false,(281569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[14, 204, 21, 227, 40, 41],⟨areaIndex (3,4,7),true,(88239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[3, 200, 22, 44, 31, 1],⟨areaIndex (2,5,8),false,(39213/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(39213/125000)⟩, ⟨areaIndex (3,4,7),true,(88239/500000)⟩, ⟨areaIndex (2,5,7),false,(281569/500000)⟩,
   ⟨areaIndex (2,4,7),false,(262001/500000)⟩, ⟨areaIndex (0,5,7),false,(61351/100000)⟩, ⟨areaIndex (0,5,8),false,(390089/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(10913/31250)⟩, ⟨areaIndex (2,4,8),false,(255201/1000000)⟩, ⟨areaIndex (2,3,7),true,(24793/200000)⟩,
   ⟨areaIndex (1,3,7),true,(21523/200000)⟩, ⟨areaIndex (0,1,3),false,(30383/100000)⟩, ⟨areaIndex (2,3,8),true,(337047/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 201, 23, 45, 42, 211, 1],⟨areaIndex (3,4,8),true,(212001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[195, 0, 214, 12, 33, 231, 228],⟨areaIndex (0,5,8),true,(203259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[196, 1, 215, 13, 32, 15, 221],⟨areaIndex (1,5,8),true,(203801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 204, 24, 23, 43, 214, 4],⟨areaIndex (3,4,8),true,(213513/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[210, 21],⟨areaIndex (0,3,4),true,(697211/1000000)⟩⟩, .regular ⟨.polynomial 41,[211, 22],⟨areaIndex (1,3,4),true,(697211/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[212, 23],⟨areaIndex (2,3,4),true,(697211/1000000)⟩⟩, .regular ⟨.polynomial 1,[206, 25, 3],⟨areaIndex (0,3,8),false,(95031/200000)⟩⟩,
   .regular ⟨.polynomial 1,[207, 23, 4],⟨areaIndex (0,4,8),false,(158543/500000)⟩⟩, .regular ⟨.polynomial 45,[21, 6, 28],⟨areaIndex (1,3,5),true,(142501/200000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 32, 216],⟨areaIndex (1,3,8),true,(337299/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 32, 217],⟨areaIndex (2,3,8),true,(168829/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(168829/500000)⟩, ⟨areaIndex (1,3,8),true,(337299/1000000)⟩, ⟨areaIndex (1,3,5),true,(142501/200000)⟩,
   ⟨areaIndex (0,4,8),false,(158543/500000)⟩, ⟨areaIndex (0,3,8),false,(95031/200000)⟩, ⟨areaIndex (2,3,4),true,(697211/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(697211/1000000)⟩, ⟨areaIndex (0,3,4),true,(697211/1000000)⟩, ⟨areaIndex (3,4,8),true,(213513/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(203801/1000000)⟩, ⟨areaIndex (0,5,8),true,(203259/1000000)⟩, ⟨areaIndex (3,4,8),true,(212001/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[249, 7, 247, 245, 22],⟨areaIndex (0,2,4),true,(146713/500000)⟩⟩, .regular ⟨.polynomial 29,[250, 243, 247, 246, 23],⟨areaIndex (0,2,5),true,(282833/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[251, 8, 249, 43, 24],⟨areaIndex (1,2,4),true,(252367/1000000)⟩⟩, .regular ⟨.polynomial 31,[252, 5, 249, 44, 25],⟨areaIndex (1,2,5),true,(252369/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 231, 238, 9, 208],⟨areaIndex (1,2,3),true,(3509/31250)⟩⟩, .regular ⟨.polynomial 43,[253, 18, 246, 11, 216],⟨areaIndex (1,3,7),true,(53907/500000)⟩⟩,
   .regular ⟨.polynomial 5,[251, 19, 247, 11, 217],⟨areaIndex (2,3,7),true,(7763/62500)⟩⟩, .regular ⟨.polynomial 7,[14, 225, 248, 15, 11],⟨areaIndex (3,4,7),true,(44563/250000)⟩⟩,
   .regular ⟨.polynomial 8,[250, 226, 249, 39, 12],⟨areaIndex (3,5,7),true,(8473/50000)⟩⟩, .regular ⟨.polynomial 46,[8, 224, 248, 234, 12],⟨areaIndex (2,4,5),true,(113337/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[37, 223, 20, 228, 28],⟨areaIndex (0,7,8),true,(138881/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 224, 20, 229, 29],⟨areaIndex (1,7,8),true,(1441/10000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(1441/10000)⟩, ⟨areaIndex (0,7,8),true,(138881/1000000)⟩, ⟨areaIndex (2,4,5),true,(113337/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(8473/50000)⟩, ⟨areaIndex (3,4,7),true,(44563/250000)⟩, ⟨areaIndex (2,3,7),true,(7763/62500)⟩,
   ⟨areaIndex (1,3,7),true,(53907/500000)⟩, ⟨areaIndex (1,2,3),true,(3509/31250)⟩, ⟨areaIndex (1,2,5),true,(252369/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(252367/1000000)⟩, ⟨areaIndex (0,2,5),true,(282833/1000000)⟩, ⟨areaIndex (0,2,4),true,(146713/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[12, 225, 44, 230, 30],⟨areaIndex (2,7,8),true,(7967/62500)⟩⟩, .regular ⟨.polynomial 11,[3, 40, 228, 258, 238, 255, 224],⟨areaIndex (2,5,8),true,(143727/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 239, 227, 19, 232, 4, 29],⟨areaIndex (3,5,8),true,(43483/250000)⟩⟩, .regular ⟨.polynomial 15,[260, 230, 257, 240, 13, 23, 194],⟨areaIndex (0,4,8),true,(40331/250000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 231, 18, 241, 12, 24, 195],⟨areaIndex (1,4,8),true,(143979/1000000)⟩⟩, .regular ⟨.polynomial 36,[24, 230, 240, 6, 256, 235, 227],⟨areaIndex (4,7,8),true,(24543/250000)⟩⟩,
   .regular ⟨.polynomial 17,[229, 2, 26],⟨areaIndex (0,3,8),false,(118501/250000)⟩⟩, .regular ⟨.polynomial 50,[46, 29, 4],⟨areaIndex (0,3,5),true,(695433/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[261, 9, 238],⟨areaIndex (0,3,8),true,(324881/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 10, 3],⟨areaIndex (0,4,7),true,(398377/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 31, 7],⟨areaIndex (1,3,5),true,(89379/125000)⟩⟩, .regular ⟨.polynomial 44,[17, 11, 241],⟨areaIndex (1,3,8),true,(172457/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(172457/500000)⟩, ⟨areaIndex (1,3,5),true,(89379/125000)⟩, ⟨areaIndex (0,4,7),true,(398377/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(324881/1000000)⟩, ⟨areaIndex (0,3,5),true,(695433/1000000)⟩, ⟨areaIndex (0,3,8),false,(118501/250000)⟩,
   ⟨areaIndex (4,7,8),true,(24543/250000)⟩, ⟨areaIndex (1,4,8),true,(143979/1000000)⟩, ⟨areaIndex (0,4,8),true,(40331/250000)⟩,
   ⟨areaIndex (3,5,8),true,(43483/250000)⟩, ⟨areaIndex (2,5,8),true,(143727/1000000)⟩, ⟨areaIndex (2,7,8),true,(7967/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 20,[17, 11, 242],⟨areaIndex (2,3,8),true,(8617/25000)⟩⟩, .regular ⟨.polynomial 22,[32],⟨areaIndex (0,1,3),false,(302789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[237, 18, 4, 267, 274, 32],⟨areaIndex (1,3,7),true,(108129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[238, 19, 5, 268, 272, 32],⟨areaIndex (2,3,7),true,(7793/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[239, 36, 12, 7, 27, 234],⟨areaIndex (2,4,8),false,(24421/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[240, 37, 13, 8, 239, 252],⟨areaIndex (3,5,8),false,(85103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[240, 15, 40, 9, 240],⟨areaIndex (0,5,8),false,(95331/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[12, 249, 20, 272, 241, 0],⟨areaIndex (0,5,7),false,(304793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[13, 250, 21, 273, 31, 238, 3],⟨areaIndex (2,4,7),false,(259337/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[14, 251, 22, 274, 31, 212, 45],⟨areaIndex (2,5,7),false,(557149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[15, 252, 23, 275, 41, 42],⟨areaIndex (3,4,7),true,(44671/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[3, 248, 24, 45, 33, 1],⟨areaIndex (2,5,8),false,(60413/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(60413/200000)⟩, ⟨areaIndex (3,4,7),true,(44671/250000)⟩, ⟨areaIndex (2,5,7),false,(557149/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(259337/500000)⟩, ⟨areaIndex (0,5,7),false,(304793/500000)⟩, ⟨areaIndex (0,5,8),false,(95331/250000)⟩,
   ⟨areaIndex (3,5,8),false,(85103/250000)⟩, ⟨areaIndex (2,4,8),false,(24421/100000)⟩, ⟨areaIndex (2,3,7),true,(7793/62500)⟩,
   ⟨areaIndex (1,3,7),true,(108129/1000000)⟩, ⟨areaIndex (0,1,3),false,(302789/1000000)⟩, ⟨areaIndex (2,3,8),true,(8617/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 249, 25, 46, 43, 259, 1],⟨areaIndex (3,4,8),true,(171/800)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[243, 0, 262, 12, 35, 17, 276],⟨areaIndex (0,5,8),true,(3189/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[244, 1, 263, 13, 34, 15, 269],⟨areaIndex (1,5,8),true,(5173/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 252, 26, 25, 44, 262, 4],⟨areaIndex (3,4,8),true,(215959/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[258, 22],⟨areaIndex (2,3,4),true,(349011/500000)⟩⟩, .regular ⟨.polynomial 1,[20, 25, 1],⟨areaIndex (0,3,4),true,(175541/250000)⟩⟩,
   .regular ⟨.polynomial 1,[253, 26, 2],⟨areaIndex (0,3,8),false,(235779/500000)⟩⟩, .regular ⟨.polynomial 1,[254, 22, 3],⟨areaIndex (0,4,8),false,(308001/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 6, 29],⟨areaIndex (0,3,5),true,(702909/1000000)⟩⟩, .regular ⟨.polynomial 51,[21, 28, 5],⟨areaIndex (1,3,4),true,(176213/250000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 7, 31],⟨areaIndex (1,3,5),true,(362883/500000)⟩⟩, .regular ⟨.polynomial 26,[20, 35, 265],⟨areaIndex (1,3,8),true,(345229/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(345229/1000000)⟩, ⟨areaIndex (1,3,5),true,(362883/500000)⟩, ⟨areaIndex (1,3,4),true,(176213/250000)⟩,
   ⟨areaIndex (0,3,5),true,(702909/1000000)⟩, ⟨areaIndex (0,4,8),false,(308001/1000000)⟩, ⟨areaIndex (0,3,8),false,(235779/500000)⟩,
   ⟨areaIndex (0,3,4),true,(175541/250000)⟩, ⟨areaIndex (2,3,4),true,(349011/500000)⟩, ⟨areaIndex (3,4,8),true,(215959/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(5173/25000)⟩, ⟨areaIndex (0,5,8),true,(3189/15625)⟩, ⟨areaIndex (3,4,8),true,(171/800)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[20, 35, 266],⟨areaIndex (2,3,8),true,(8629/25000)⟩⟩, .regular ⟨.polynomial 28,[298, 7, 296, 294, 23],⟨areaIndex (0,2,4),true,(73989/250000)⟩⟩,
   .regular ⟨.polynomial 29,[299, 5, 296, 295, 24],⟨areaIndex (0,2,5),true,(286541/1000000)⟩⟩, .regular ⟨.polynomial 30,[300, 5, 298, 46, 25],⟨areaIndex (1,2,4),true,(31961/125000)⟩⟩,
   .regular ⟨.polynomial 31,[301, 5, 298, 47, 26],⟨areaIndex (1,2,5),true,(257403/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 280, 287, 12, 257],⟨areaIndex (1,2,3),true,(112777/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[302, 19, 295, 8, 265],⟨areaIndex (1,3,7),true,(27261/250000)⟩⟩, .regular ⟨.polynomial 5,[300, 20, 296, 14, 266],⟨areaIndex (2,3,7),true,(62447/500000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 274, 297, 16, 13],⟨areaIndex (3,4,7),true,(18107/100000)⟩⟩, .regular ⟨.polynomial 8,[12, 275, 298, 42, 14],⟨areaIndex (3,5,7),true,(172929/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 273, 297, 283, 14],⟨areaIndex (2,4,5),true,(29361/250000)⟩⟩, .regular ⟨.polynomial 33,[38, 272, 21, 277, 29],⟨areaIndex (0,7,8),true,(28903/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(28903/200000)⟩, ⟨areaIndex (2,4,5),true,(29361/250000)⟩, ⟨areaIndex (3,5,7),true,(172929/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(18107/100000)⟩, ⟨areaIndex (2,3,7),true,(62447/500000)⟩, ⟨areaIndex (1,3,7),true,(27261/250000)⟩,
   ⟨areaIndex (1,2,3),true,(112777/1000000)⟩, ⟨areaIndex (1,2,5),true,(257403/1000000)⟩, ⟨areaIndex (1,2,4),true,(31961/125000)⟩,
   ⟨areaIndex (0,2,5),true,(286541/1000000)⟩, ⟨areaIndex (0,2,4),true,(73989/250000)⟩, ⟨areaIndex (2,3,8),true,(8629/25000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 34,[12, 273, 21, 278, 30],⟨areaIndex (1,7,8),true,(75423/500000)⟩⟩, .regular ⟨.polynomial 39,[12, 274, 47, 279, 31],⟨areaIndex (2,7,8),true,(133563/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 41, 277, 307, 287, 17, 273],⟨areaIndex (2,5,8),true,(147161/1000000)⟩⟩, .regular ⟨.polynomial 48,[5, 288, 276, 22, 281, 4, 30],⟨areaIndex (3,5,8),true,(88611/500000)⟩⟩,
   .regular ⟨.polynomial 15,[309, 279, 19, 289, 13, 24, 243],⟨areaIndex (0,4,8),true,(40971/250000)⟩⟩, .regular ⟨.polynomial 49,[11, 280, 18, 290, 12, 25, 244],⟨areaIndex (1,4,8),true,(147269/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 279, 289, 6, 305, 284, 276],⟨areaIndex (4,7,8),true,(99291/1000000)⟩⟩, .regular ⟨.polynomial 17,[46, 2, 27],⟨areaIndex (0,3,4),true,(176181/250000)⟩⟩,
   .regular ⟨.polynomial 17,[279, 3, 28],⟨areaIndex (0,3,8),false,(234499/500000)⟩⟩, .regular ⟨.polynomial 50,[48, 31, 5],⟨areaIndex (0,3,5),true,(706199/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[311, 10, 288],⟨areaIndex (0,3,8),true,(66103/200000)⟩⟩, .regular ⟨.polynomial 19,[6, 11, 4],⟨areaIndex (0,4,7),true,(40769/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(40769/100000)⟩, ⟨areaIndex (0,3,8),true,(66103/200000)⟩, ⟨areaIndex (0,3,5),true,(706199/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(234499/500000)⟩, ⟨areaIndex (0,3,4),true,(176181/250000)⟩, ⟨areaIndex (4,7,8),true,(99291/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(147269/1000000)⟩, ⟨areaIndex (0,4,8),true,(40971/250000)⟩, ⟨areaIndex (3,5,8),true,(88611/500000)⟩,
   ⟨areaIndex (2,5,8),true,(147161/1000000)⟩, ⟨areaIndex (2,7,8),true,(133563/1000000)⟩, ⟨areaIndex (1,7,8),true,(75423/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 52,[40, 12, 285],⟨areaIndex (0,5,8),false,(372071/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 7, 33],⟨areaIndex (1,3,4),true,(708457/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[283, 8, 34],⟨areaIndex (1,3,8),false,(531077/1000000)⟩⟩, .regular ⟨.polynomial 47,[27, 36, 11],⟨areaIndex (1,3,5),true,(729371/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 15, 294],⟨areaIndex (1,3,8),true,(35289/100000)⟩⟩, .regular ⟨.polynomial 20,[21, 15, 295],⟨areaIndex (2,3,8),true,(351457/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10],⟨areaIndex (0,1,3),false,(73819/250000)⟩⟩, .support 54 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [296, 4] ⟨areaIndex (1,3,9),true,(1677/12500)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[291, 23, 8, 321, 328, 6],⟨areaIndex (1,3,7),true,(109863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[292, 24, 9, 322, 326, 40],⟨areaIndex (2,3,7),true,(125541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[293, 42, 17, 11, 293],⟨areaIndex (0,4,8),false,(302367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[294, 43, 18, 12, 293, 306],⟨areaIndex (3,5,8),false,(331299/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(331299/1000000)⟩, ⟨areaIndex (0,4,8),false,(302367/1000000)⟩, ⟨areaIndex (2,3,7),true,(125541/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(109863/1000000)⟩, ⟨areaIndex (1,3,9),true,(1677/12500)⟩, ⟨areaIndex (0,1,3),false,(73819/250000)⟩,
   ⟨areaIndex (2,3,8),true,(351457/1000000)⟩, ⟨areaIndex (1,3,8),true,(35289/100000)⟩, ⟨areaIndex (1,3,5),true,(729371/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(531077/1000000)⟩, ⟨areaIndex (1,3,4),true,(708457/1000000)⟩, ⟨areaIndex (0,5,8),false,(372071/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[15, 302, 24, 325, 295, 1],⟨areaIndex (0,4,7),false,(572157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[16, 303, 25, 326, 295, 12],⟨areaIndex (0,5,7),false,(9451/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[17, 304, 26, 327, 35, 265, 50],⟨areaIndex (2,5,7),false,(137593/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[18, 305, 27, 328, 19, 47],⟨areaIndex (3,4,7),true,(91283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[2, 301, 28, 50, 37, 1],⟨areaIndex (2,5,8),false,(145099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 302, 29, 51, 21, 312, 1],⟨areaIndex (3,4,8),true,(54319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[296, 0, 315, 12, 39, 20, 329],⟨areaIndex (0,5,8),true,(6467/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[297, 1, 316, 13, 38, 15, 322],⟨areaIndex (1,5,8),true,(210307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 305, 30, 29, 51, 315, 4],⟨areaIndex (3,4,8),true,(219183/1000000)⟩⟩, .regular ⟨.polynomial 42,[311, 26],⟨areaIndex (2,3,4),true,(699141/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 29, 1],⟨areaIndex (0,3,4),true,(356791/500000)⟩⟩, .regular ⟨.polynomial 1,[306, 30, 2],⟨areaIndex (0,3,8),false,(232887/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(232887/500000)⟩, ⟨areaIndex (0,3,4),true,(356791/500000)⟩, ⟨areaIndex (2,3,4),true,(699141/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(219183/1000000)⟩, ⟨areaIndex (1,5,8),true,(210307/1000000)⟩, ⟨areaIndex (0,5,8),true,(6467/31250)⟩,
   ⟨areaIndex (3,4,8),true,(54319/250000)⟩, ⟨areaIndex (2,5,8),false,(145099/500000)⟩, ⟨areaIndex (3,4,7),true,(91283/500000)⟩,
   ⟨areaIndex (2,5,7),false,(137593/250000)⟩, ⟨areaIndex (0,5,7),false,(9451/15625)⟩, ⟨areaIndex (0,4,7),false,(572157/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 1,[307, 25, 3],⟨areaIndex (0,4,8),false,(299143/1000000)⟩⟩, .regular ⟨.polynomial 25,[26, 6, 33],⟨areaIndex (0,3,5),true,(714681/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[2, 339, 316],⟨areaIndex (0,7,8),false,(139887/500000)⟩⟩, .regular ⟨.polynomial 56,[8, 39, 312],⟨areaIndex (0,5,7),true,(444459/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 34, 7],⟨areaIndex (1,3,4),true,(359671/500000)⟩⟩, .regular ⟨.polynomial 45,[24, 9, 37],⟨areaIndex (1,3,5),true,(740419/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 41, 320],⟨areaIndex (1,3,8),true,(353709/1000000)⟩⟩, .regular ⟨.polynomial 27,[21, 41, 321],⟨areaIndex (2,3,8),true,(44013/125000)⟩⟩,
   .regular ⟨.polynomial 28,[353, 9, 351, 349, 25],⟨areaIndex (0,2,4),true,(307083/1000000)⟩⟩, .regular ⟨.polynomial 29,[354, 7, 351, 350, 26],⟨areaIndex (0,2,5),true,(14877/50000)⟩⟩,
   .regular ⟨.polynomial 30,[355, 5, 353, 52, 27],⟨areaIndex (1,2,4),true,(66733/250000)⟩⟩, .regular ⟨.polynomial 31,[356, 5, 353, 53, 28],⟨areaIndex (1,2,5),true,(134361/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(134361/500000)⟩, ⟨areaIndex (1,2,4),true,(66733/250000)⟩, ⟨areaIndex (0,2,5),true,(14877/50000)⟩,
   ⟨areaIndex (0,2,4),true,(307083/1000000)⟩, ⟨areaIndex (2,3,8),true,(44013/125000)⟩, ⟨areaIndex (1,3,8),true,(353709/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(740419/1000000)⟩, ⟨areaIndex (1,3,4),true,(359671/500000)⟩, ⟨areaIndex (0,5,7),true,(444459/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(139887/500000)⟩, ⟨areaIndex (0,3,5),true,(714681/1000000)⟩, ⟨areaIndex (0,4,8),false,(299143/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 57,[1, 28, 342, 7, 315],⟨areaIndex (1,2,3),true,(114849/1000000)⟩⟩, .regular ⟨.polynomial 43,[357, 21, 350, 8, 320],⟨areaIndex (1,3,7),true,(55661/500000)⟩⟩,
   .regular ⟨.polynomial 5,[355, 22, 351, 16, 321],⟨areaIndex (2,3,7),true,(126069/1000000)⟩⟩, .regular ⟨.polynomial 7,[16, 329, 352, 18, 15],⟨areaIndex (3,4,7),true,(93121/500000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 327, 351, 337, 15],⟨areaIndex (2,4,5),true,(124381/1000000)⟩⟩, .regular ⟨.polynomial 58,[354, 326, 13, 331, 14],⟨areaIndex (3,5,7),true,(178657/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[43, 327, 23, 332, 30],⟨areaIndex (0,7,8),true,(150871/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 328, 23, 333, 31],⟨areaIndex (1,7,8),true,(79163/500000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 329, 53, 334, 32],⟨areaIndex (2,7,8),true,(2803/20000)⟩⟩, .regular ⟨.polynomial 11,[4, 46, 332, 362, 342, 19, 328],⟨areaIndex (2,5,8),true,(37983/250000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 53, 331, 23, 336, 357, 33],⟨areaIndex (3,5,8),true,(182277/1000000)⟩⟩, .regular ⟨.polynomial 15,[364, 334, 21, 344, 13, 26, 298],⟨areaIndex (0,4,8),true,(168767/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(168767/1000000)⟩, ⟨areaIndex (3,5,8),true,(182277/1000000)⟩, ⟨areaIndex (2,5,8),true,(37983/250000)⟩,
   ⟨areaIndex (2,7,8),true,(2803/20000)⟩, ⟨areaIndex (1,7,8),true,(79163/500000)⟩, ⟨areaIndex (0,7,8),true,(150871/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(178657/1000000)⟩, ⟨areaIndex (2,4,5),true,(124381/1000000)⟩, ⟨areaIndex (3,4,7),true,(93121/500000)⟩,
   ⟨areaIndex (2,3,7),true,(126069/1000000)⟩, ⟨areaIndex (1,3,7),true,(55661/500000)⟩, ⟨areaIndex (1,2,3),true,(114849/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 49,[11, 335, 18, 345, 12, 27, 299],⟨areaIndex (1,4,8),true,(76317/500000)⟩⟩, .regular ⟨.polynomial 36,[26, 334, 344, 6, 360, 339, 331],⟨areaIndex (4,7,8),true,(101169/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[51, 2, 29],⟨areaIndex (0,3,4),true,(143693/200000)⟩⟩, .regular ⟨.polynomial 17,[334, 3, 30],⟨areaIndex (0,3,8),false,(460891/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[53, 33, 5],⟨areaIndex (0,3,5),true,(89967/125000)⟩⟩, .regular ⟨.polynomial 37,[366, 10, 343],⟨areaIndex (0,3,8),true,(336871/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 11, 4],⟨areaIndex (0,4,7),true,(420807/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 6, 34],⟨areaIndex (1,3,4),true,(362763/500000)⟩⟩,
   .regular ⟨.polynomial 53,[337, 7, 35],⟨areaIndex (1,3,8),false,(65311/125000)⟩⟩, .regular ⟨.polynomial 47,[26, 37, 10],⟨areaIndex (1,3,5),true,(746293/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 14, 348],⟨areaIndex (1,3,8),true,(45331/125000)⟩⟩, .regular ⟨.polynomial 20,[20, 14, 349],⟨areaIndex (2,3,8),true,(359219/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(359219/1000000)⟩, ⟨areaIndex (1,3,8),true,(45331/125000)⟩, ⟨areaIndex (1,3,5),true,(746293/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(65311/125000)⟩, ⟨areaIndex (1,3,4),true,(362763/500000)⟩, ⟨areaIndex (0,4,7),true,(420807/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(336871/1000000)⟩, ⟨areaIndex (0,3,5),true,(89967/125000)⟩, ⟨areaIndex (0,3,8),false,(460891/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(143693/200000)⟩, ⟨areaIndex (4,7,8),true,(101169/1000000)⟩, ⟨areaIndex (1,4,8),true,(76317/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 22,[9],⟨areaIndex (0,1,3),false,(56307/200000)⟩⟩, .support 54 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [350, 4] ⟨areaIndex (1,3,9),true,(136503/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[345, 22, 7, 375, 382, 6],⟨areaIndex (1,3,7),true,(22531/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[346, 23, 8, 376, 380, 41],⟨areaIndex (2,3,7),true,(25413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[347, 43, 16, 10, 347],⟨areaIndex (0,4,8),false,(292787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[348, 44, 17, 11, 347, 360],⟨areaIndex (3,5,8),false,(318949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[348, 19, 47, 12, 348],⟨areaIndex (0,5,8),false,(360989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[15, 357, 24, 380, 350, 2],⟨areaIndex (0,4,7),false,(565357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[16, 358, 25, 381, 350, 1],⟨areaIndex (0,5,7),false,(119557/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[17, 359, 26, 382, 35, 320, 52],⟨areaIndex (2,5,7),false,(107897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[18, 360, 27, 383, 19, 49],⟨areaIndex (3,4,7),true,(189201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[2, 356, 28, 52, 37, 1],⟨areaIndex (2,5,8),false,(273109/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(273109/1000000)⟩, ⟨areaIndex (3,4,7),true,(189201/1000000)⟩, ⟨areaIndex (2,5,7),false,(107897/200000)⟩,
   ⟨areaIndex (0,5,7),false,(119557/200000)⟩, ⟨areaIndex (0,4,7),false,(565357/1000000)⟩, ⟨areaIndex (0,5,8),false,(360989/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(318949/1000000)⟩, ⟨areaIndex (0,4,8),false,(292787/1000000)⟩, ⟨areaIndex (2,3,7),true,(25413/200000)⟩,
   ⟨areaIndex (1,3,7),true,(22531/200000)⟩, ⟨areaIndex (1,3,9),true,(136503/1000000)⟩, ⟨areaIndex (0,1,3),false,(56307/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 357, 29, 53, 21, 367, 1],⟨areaIndex (3,4,8),true,(223609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[354, 0, 24, 14, 393, 356],⟨areaIndex (0,3,8),false,(45393/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[352, 1, 371, 14, 40, 21, 385],⟨areaIndex (0,5,8),true,(21263/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[353, 2, 372, 15, 39, 17, 378],⟨areaIndex (1,5,8),true,(54033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[354, 3, 373, 16, 354],⟨areaIndex (2,3,8),false,(55293/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 367, 32, 13, 36, 372, 364],⟨areaIndex (4,5,7),true,(49139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 363, 33, 32, 56, 373, 7],⟨areaIndex (3,4,8),true,(224583/1000000)⟩⟩, .regular ⟨.polynomial 42,[369, 29],⟨areaIndex (2,3,4),true,(701019/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[26, 32, 1],⟨areaIndex (0,3,4),true,(730221/1000000)⟩⟩, .regular ⟨.polynomial 1,[364, 27, 2],⟨areaIndex (0,4,8),false,(287387/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 7, 35],⟨areaIndex (0,3,5),true,(365889/500000)⟩⟩, .regular ⟨.polynomial 55,[9, 396, 373],⟨areaIndex (0,7,8),false,(26793/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(26793/100000)⟩, ⟨areaIndex (0,3,5),true,(365889/500000)⟩, ⟨areaIndex (0,4,8),false,(287387/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(730221/1000000)⟩, ⟨areaIndex (2,3,4),true,(701019/1000000)⟩, ⟨areaIndex (3,4,8),true,(224583/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(49139/500000)⟩, ⟨areaIndex (2,3,8),false,(55293/100000)⟩, ⟨areaIndex (1,5,8),true,(54033/250000)⟩,
   ⟨areaIndex (0,5,8),true,(21263/100000)⟩, ⟨areaIndex (0,3,8),false,(45393/100000)⟩, ⟨areaIndex (3,4,8),true,(223609/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 56,[9, 41, 369],⟨areaIndex (0,5,7),true,(456501/1000000)⟩⟩, .regular ⟨.polynomial 51,[26, 36, 6],⟨areaIndex (1,3,4),true,(147973/200000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 10, 39],⟨areaIndex (1,3,5),true,(761057/1000000)⟩⟩, .regular ⟨.polynomial 26,[24, 43, 377],⟨areaIndex (1,3,8),true,(363981/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[24, 43, 378],⟨areaIndex (2,3,8),true,(72043/200000)⟩⟩, .regular ⟨.polynomial 28,[410, 8, 408, 406, 28],⟨areaIndex (0,2,4),true,(327567/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[411, 7, 408, 407, 29],⟨areaIndex (0,2,5),true,(31771/100000)⟩⟩, .regular ⟨.polynomial 30,[412, 5, 410, 54, 30],⟨areaIndex (1,2,4),true,(143759/500000)⟩⟩,
   .regular ⟨.polynomial 31,[413, 5, 410, 55, 31],⟨areaIndex (1,2,5),true,(289339/1000000)⟩⟩, .regular ⟨.polynomial 57,[1, 31, 399, 7, 372],⟨areaIndex (1,2,3),true,(4833/40000)⟩⟩,
   .regular ⟨.polynomial 43,[414, 23, 407, 8, 377],⟨areaIndex (1,3,7),true,(1793/15625)⟩⟩, .regular ⟨.polynomial 5,[412, 24, 408, 15, 378],⟨areaIndex (2,3,7),true,(16009/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(16009/125000)⟩, ⟨areaIndex (1,3,7),true,(1793/15625)⟩, ⟨areaIndex (1,2,3),true,(4833/40000)⟩,
   ⟨areaIndex (1,2,5),true,(289339/1000000)⟩, ⟨areaIndex (1,2,4),true,(143759/500000)⟩, ⟨areaIndex (0,2,5),true,(31771/100000)⟩,
   ⟨areaIndex (0,2,4),true,(327567/1000000)⟩, ⟨areaIndex (2,3,8),true,(72043/200000)⟩, ⟨areaIndex (1,3,8),true,(363981/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(761057/1000000)⟩, ⟨areaIndex (1,3,4),true,(147973/200000)⟩, ⟨areaIndex (0,5,7),true,(456501/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 7,[15, 386, 409, 17, 22],⟨areaIndex (3,4,7),true,(195617/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 384, 408, 394, 15],⟨areaIndex (2,4,5),true,(136097/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[411, 383, 13, 388, 14],⟨areaIndex (3,5,7),true,(95367/500000)⟩⟩, .regular ⟨.polynomial 33,[45, 384, 24, 389, 33],⟨areaIndex (0,7,8),true,(5007/31250)⟩⟩,
   .regular ⟨.polynomial 34,[12, 385, 24, 390, 34],⟨areaIndex (1,7,8),true,(3383/20000)⟩⟩, .regular ⟨.polynomial 39,[12, 386, 55, 391, 35],⟨areaIndex (2,7,8),true,(149333/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 54, 387, 21, 392, 413, 34],⟨areaIndex (3,5,8),true,(96177/500000)⟩⟩, .regular ⟨.polynomial 15,[420, 390, 20, 400, 12, 24, 354],⟨areaIndex (0,4,8),true,(88643/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 391, 17, 401, 11, 25, 355],⟨areaIndex (1,4,8),true,(162067/1000000)⟩⟩, .regular ⟨.polynomial 16,[24, 390, 1, 6, 51, 27, 36],⟨areaIndex (3,4,8),true,(14097/62500)⟩⟩,
   .regular ⟨.polynomial 36,[25, 391, 401, 6, 417, 396, 388],⟨areaIndex (4,7,8),true,(25979/250000)⟩⟩, .regular ⟨.polynomial 17,[53, 3, 1],⟨areaIndex (0,3,4),true,(739709/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(739709/1000000)⟩, ⟨areaIndex (4,7,8),true,(25979/250000)⟩, ⟨areaIndex (3,4,8),true,(14097/62500)⟩,
   ⟨areaIndex (1,4,8),true,(162067/1000000)⟩, ⟨areaIndex (0,4,8),true,(88643/500000)⟩, ⟨areaIndex (3,5,8),true,(96177/500000)⟩,
   ⟨areaIndex (2,7,8),true,(149333/1000000)⟩, ⟨areaIndex (1,7,8),true,(3383/20000)⟩, ⟨areaIndex (0,7,8),true,(5007/31250)⟩,
   ⟨areaIndex (3,5,7),true,(95367/500000)⟩, ⟨areaIndex (2,4,5),true,(136097/1000000)⟩, ⟨areaIndex (3,4,7),true,(195617/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 17,[391, 4, 2],⟨areaIndex (0,3,8),false,(446003/1000000)⟩⟩, .regular ⟨.polynomial 50,[55, 34, 6],⟨areaIndex (0,3,5),true,(148371/200000)⟩⟩,
   .regular ⟨.polynomial 37,[423, 10, 400],⟨areaIndex (0,3,8),true,(21639/62500)⟩⟩, .regular ⟨.polynomial 19,[7, 11, 4],⟨areaIndex (0,4,7),true,(220713/500000)⟩⟩,
   .regular ⟨.polynomial 53,[393, 7, 6],⟨areaIndex (1,3,8),false,(253343/500000)⟩⟩, .regular ⟨.polynomial 44,[18, 12, 403],⟨areaIndex (1,3,8),true,(188451/500000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 12, 404],⟨areaIndex (2,3,8),true,(74081/200000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(260291/1000000)⟩⟩,
   .support 54 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [405, 3] ⟨areaIndex (1,3,9),true,(35203/250000)⟩, .regular ⟨.polynomial 59,[19],⟨areaIndex (2,3,4),false,(863903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[401, 21, 6, 431, 435, 38],⟨areaIndex (2,3,7),true,(129811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[402, 13, 15, 8, 401, 414],⟨areaIndex (3,5,8),false,(299393/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(299393/1000000)⟩, ⟨areaIndex (2,3,7),true,(129811/1000000)⟩, ⟨areaIndex (2,3,4),false,(863903/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(35203/250000)⟩, ⟨areaIndex (0,1,3),false,(260291/1000000)⟩, ⟨areaIndex (2,3,8),true,(74081/200000)⟩,
   ⟨areaIndex (1,3,8),true,(188451/500000)⟩, ⟨areaIndex (1,3,8),false,(253343/500000)⟩, ⟨areaIndex (0,4,7),true,(220713/500000)⟩,
   ⟨areaIndex (0,3,8),true,(21639/62500)⟩, ⟨areaIndex (0,3,5),true,(148371/200000)⟩, ⟨areaIndex (0,3,8),false,(446003/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[402, 17, 45, 9, 402],⟨areaIndex (0,5,8),false,(341559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[12, 411, 21, 434, 403, 0],⟨areaIndex (0,5,7),false,(584309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[13, 412, 22, 435, 31, 373, 50],⟨areaIndex (2,5,7),false,(519447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[14, 413, 23, 436, 15, 17],⟨areaIndex (3,4,7),true,(8051/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 409, 24, 49, 16, 419, 0],⟨areaIndex (3,4,8),true,(58833/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[406, 0, 20, 11, 445, 408],⟨areaIndex (0,3,8),false,(107967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[8, 1, 423, 11, 447, 446, 445],⟨areaIndex (0,1,8),true,(1636/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[9, 2, 424, 12, 36, 17, 438],⟨areaIndex (0,5,8),true,(112031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 3, 425, 13, 10],⟨areaIndex (2,3,8),false,(535571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 419, 27, 10, 31, 424, 416],⟨areaIndex (4,5,7),true,(100483/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[420, 23],⟨areaIndex (2,3,4),true,(351883/500000)⟩⟩, .regular ⟨.polynomial 1,[20, 27, 6],⟨areaIndex (0,3,4),true,(379421/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(379421/500000)⟩, ⟨areaIndex (2,3,4),true,(351883/500000)⟩, ⟨areaIndex (4,5,7),true,(100483/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(535571/1000000)⟩, ⟨areaIndex (0,5,8),true,(112031/500000)⟩, ⟨areaIndex (0,1,8),true,(1636/15625)⟩,
   ⟨areaIndex (0,3,8),false,(107967/250000)⟩, ⟨areaIndex (3,4,8),true,(58833/250000)⟩, ⟨areaIndex (3,4,7),true,(8051/40000)⟩,
   ⟨areaIndex (2,5,7),false,(519447/1000000)⟩, ⟨areaIndex (0,5,7),false,(584309/1000000)⟩, ⟨areaIndex (0,5,8),false,(341559/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 1,[415, 21, 7],⟨areaIndex (0,4,8),false,(53457/200000)⟩⟩, .regular ⟨.polynomial 25,[22, 5, 30],⟨areaIndex (0,3,5),true,(9533/12500)⟩⟩,
   .regular ⟨.polynomial 55,[8, 447, 424],⟨areaIndex (0,7,8),false,(61467/250000)⟩⟩, .regular ⟨.polynomial 56,[7, 35, 420],⟨areaIndex (0,5,7),true,(238643/500000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 31, 11],⟨areaIndex (1,3,4),true,(774301/1000000)⟩⟩, .regular ⟨.polynomial 28,[458, 5, 456, 454, 21],⟨areaIndex (0,2,4),true,(22783/62500)⟩⟩,
   .regular ⟨.polynomial 30,[459, 1, 457, 44, 22],⟨areaIndex (1,2,4),true,(162857/500000)⟩⟩, .regular ⟨.polynomial 57,[0, 22, 445, 2, 418],⟨areaIndex (1,2,3),true,(26361/200000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 15, 8, 437, 22],⟨areaIndex (0,4,8),true,(180989/1000000)⟩⟩, .regular ⟨.polynomial 46,[3, 428, 452, 438, 8],⟨areaIndex (2,4,5),true,(159193/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[455, 427, 6, 432, 7],⟨areaIndex (3,5,7),true,(215711/1000000)⟩⟩, .regular ⟨.polynomial 33,[32, 428, 15, 433, 23],⟨areaIndex (0,7,8),true,(177147/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(177147/1000000)⟩, ⟨areaIndex (3,5,7),true,(215711/1000000)⟩, ⟨areaIndex (2,4,5),true,(159193/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(180989/1000000)⟩, ⟨areaIndex (1,2,3),true,(26361/200000)⟩, ⟨areaIndex (1,2,4),true,(162857/500000)⟩,
   ⟨areaIndex (0,2,4),true,(22783/62500)⟩, ⟨areaIndex (1,3,4),true,(774301/1000000)⟩, ⟨areaIndex (0,5,7),true,(238643/500000)⟩,
   ⟨areaIndex (0,7,8),false,(61467/250000)⟩, ⟨areaIndex (0,3,5),true,(9533/12500)⟩, ⟨areaIndex (0,4,8),false,(53457/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 33,[33, 429, 16, 434, 9],⟨areaIndex (3,5,8),true,(215711/1000000)⟩⟩, .regular ⟨.polynomial 60,[5, 4, 14, 18, 6, 34, 426],⟨areaIndex (0,2,8),true,(7349/31250)⟩⟩,
   .regular ⟨.polynomial 13,[12, 443, 1, 8, 35, 4, 28],⟨areaIndex (0,5,8),true,(118459/500000)⟩⟩, .regular ⟨.polynomial 61,[9, 432, 444, 11, 1, 17, 24],⟨areaIndex (0,4,8),true,(98103/500000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 433, 0, 5, 37, 18, 26],⟨areaIndex (3,4,8),true,(15797/62500)⟩⟩, .regular ⟨.polynomial 17,[432, 1, 0],⟨areaIndex (0,3,8),false,(399883/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[463, 6, 440],⟨areaIndex (0,3,8),true,(363147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[434, 2, 3, 0, 433, 446],⟨areaIndex (3,5,8),false,(130187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,8, true⟩,[2, 442, 8, 465, 5, 0],⟨areaIndex (5,7,8),false,(42083/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(42083/500000)⟩, ⟨areaIndex (3,5,8),false,(130187/500000)⟩, ⟨areaIndex (0,3,8),true,(363147/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(399883/1000000)⟩, ⟨areaIndex (3,4,8),true,(15797/62500)⟩, ⟨areaIndex (0,4,8),true,(98103/500000)⟩,
   ⟨areaIndex (0,5,8),true,(118459/500000)⟩, ⟨areaIndex (0,2,8),true,(7349/31250)⟩, ⟨areaIndex (3,5,8),true,(215711/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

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
  exact false_of_endpoints (l := 438) (u := 0)
    (index := areaIndex (5,7,8)) (low := (93/1000))
    (high := (42083/500000)) hb36
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmmStage0
