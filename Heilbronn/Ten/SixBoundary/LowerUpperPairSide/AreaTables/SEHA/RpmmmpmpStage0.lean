module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(287923/1000000)), ((21139/200000),(186321/500000)), ((242373/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((28237/200000),(293619/500000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((431221/1000000),(907/1000)), ((85137/250000),(405577/500000)), ((215249/1000000),(645551/1000000)), ((466683/1000000),(827811/1000000)), ((71/100),(1)), ((119863/1000000),(275737/500000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(90226537471/200000000000)⟩, ⟨areaIndex (1,4,9),false,(89005106213/100000000000)⟩, ⟨areaIndex (1,3,4),false,(17590848043/20000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(258424945803/500000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(83833183913/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(13457899787/100000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(5660402953/50000000000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(385826886197/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(65849315023/250000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(10994893787/100000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (90226537471/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (89005106213/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (17590848043/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (258424945803/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (83833183913/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13457899787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (5660402953/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (385826886197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (65849315023/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (10994893787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,5,7) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 4 3 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 0 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 7 0 4 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 9 0 1 3 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 0 1 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(3,8,9),(0,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(0,3,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 4 3 5 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 4 0 3 7 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 4 1 3 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 8 0 3 4 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,5,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (3,7,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (4,7,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 1 4 0 2 3 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,2,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,2,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,3,4,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 8],⟨areaIndex (0,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 38, 18],⟨areaIndex (0,4,7),false,(163083/250000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 36, 12],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[35, 34, 12],⟨areaIndex (0,5,7),true,(37401/125000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 28, 48, 33, 7],⟨areaIndex (0,1,9),true,(24091/250000)⟩⟩, .regular ⟨.polynomial 5,[35, 32, 34, 33, 6],⟨areaIndex (1,2,3),true,(101667/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 16, 39, 31, 7],⟨areaIndex (0,4,8),true,(5349/50000)⟩⟩, .regular ⟨.polynomial 7,[46, 17, 0, 23, 11],⟨areaIndex (3,4,8),true,(231299/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 17, 4, 23, 7],⟨areaIndex (3,5,7),true,(26027/200000)⟩⟩, .regular ⟨.polynomial 9,[39, 45, 29, 54, 34, 50, 16],⟨areaIndex (1,2,8),true,(3471/25000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 3, 19, 49, 25, 45, 8],⟨areaIndex (3,5,8),true,(6677/50000)⟩⟩, .regular ⟨.polynomial 11,[49, 36, 0, 55, 47, 37, 13],⟨areaIndex (0,5,8),true,(33191/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(33191/250000)⟩, ⟨areaIndex (3,5,8),true,(6677/50000)⟩, ⟨areaIndex (1,2,8),true,(3471/25000)⟩,
   ⟨areaIndex (3,5,7),true,(26027/200000)⟩, ⟨areaIndex (3,4,8),true,(231299/1000000)⟩, ⟨areaIndex (0,4,8),true,(5349/50000)⟩,
   ⟨areaIndex (1,2,3),true,(101667/1000000)⟩, ⟨areaIndex (0,1,9),true,(24091/250000)⟩, ⟨areaIndex (0,5,7),true,(37401/125000)⟩,
   ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(163083/250000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 26, 22, 49, 45, 27, 9],⟨areaIndex (3,4,7),true,(197659/1000000)⟩⟩, .regular ⟨.polynomial 13,[58, 24, 50, 37, 55, 29, 17],⟨areaIndex (1,3,7),true,(9913/100000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 22, 38, 45, 9, 26, 18],⟨areaIndex (1,7,8),true,(95131/1000000)⟩⟩, .regular ⟨.polynomial 15,[54, 23, 8, 29, 51, 26, 15],⟨areaIndex (0,7,9),true,(44527/200000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 9, 8],⟨areaIndex (0,3,8),false,(500053/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 48, 29],⟨areaIndex (0,4,7),true,(14649/50000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 43, 38],⟨areaIndex (1,2,4),true,(8121/25000)⟩⟩, .regular ⟨.polynomial 19,[21, 44, 11],⟨areaIndex (1,3,8),false,(138811/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 5, 35],⟨areaIndex (1,3,8),true,(287261/1000000)⟩⟩, .regular ⟨.polynomial 21,[49],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .support 22 ⟨areaIndex (3,8,9), areaIndex (0,3,8), areaIndex (0,3,9), (1023/1000)⟩ [35, 5] ⟨areaIndex (0,3,9),true,(142621/1000000)⟩, .support 23 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [36, 3] ⟨areaIndex (1,3,9),true,(127569/1000000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(127569/1000000)⟩, ⟨areaIndex (0,3,9),true,(142621/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (1,3,8),true,(287261/1000000)⟩, ⟨areaIndex (1,3,8),false,(138811/250000)⟩, ⟨areaIndex (1,2,4),true,(8121/25000)⟩,
   ⟨areaIndex (0,4,7),true,(14649/50000)⟩, ⟨areaIndex (0,3,8),false,(500053/1000000)⟩, ⟨areaIndex (0,7,9),true,(44527/200000)⟩,
   ⟨areaIndex (1,7,8),true,(95131/1000000)⟩, ⟨areaIndex (1,3,7),true,(9913/100000)⟩, ⟨areaIndex (3,4,7),true,(197659/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[46],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,5, false⟩,[32, 12, 7, 62, 31, 30],⟨areaIndex (0,5,7),false,(632321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[33, 13, 8, 63, 71, 54],⟨areaIndex (1,3,7),true,(28157/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[34, 14, 9, 64, 71, 29],⟨areaIndex (1,4,7),false,(8573/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[35, 20, 21, 64, 74, 22, 9],⟨areaIndex (1,2,8),true,(171263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[36, 21, 22, 65, 24, 5, 53],⟨areaIndex (1,8,9),true,(299241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[13, 45, 61, 67, 68, 19],⟨areaIndex (3,5,7),true,(76953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[5, 40, 62, 19, 69, 0],⟨areaIndex (3,5,8),true,(67193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[34, 24, 57, 11, 75, 70, 67],⟨areaIndex (0,5,8),true,(156547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[34, 43, 3, 58, 78, 40, 10],⟨areaIndex (0,3,8),false,(425663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[35, 44, 4, 59, 29, 38],⟨areaIndex (0,8,9),false,(241037/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[36, 45, 5, 60, 37, 11],⟨areaIndex (1,3,8),false,(249303/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(249303/500000)⟩, ⟨areaIndex (0,8,9),false,(241037/500000)⟩, ⟨areaIndex (0,3,8),false,(425663/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(156547/1000000)⟩, ⟨areaIndex (3,5,8),true,(67193/500000)⟩, ⟨areaIndex (3,5,7),true,(76953/500000)⟩,
   ⟨areaIndex (1,8,9),true,(299241/1000000)⟩, ⟨areaIndex (1,2,8),true,(171263/1000000)⟩, ⟨areaIndex (1,4,7),false,(8573/15625)⟩,
   ⟨areaIndex (1,3,7),true,(28157/250000)⟩, ⟨areaIndex (0,5,7),false,(632321/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 25,[21, 44],⟨areaIndex (1,4,9),true,(694981/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 74, 52],⟨areaIndex (0,7,8),false,(239663/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 63, 58],⟨areaIndex (1,2,4),true,(357263/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 24, 54],⟨areaIndex (1,3,8),true,(300759/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[86, 3, 84, 69, 43],⟨areaIndex (0,1,9),true,(96481/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 17, 70, 69, 42],⟨areaIndex (1,2,3),true,(3093/25000)⟩⟩,
   .regular ⟨.polynomial 29,[80, 57, 79, 10, 8],⟨areaIndex (3,5,7),true,(45247/250000)⟩⟩, .regular ⟨.polynomial 30,[80, 51, 27, 58, 5],⟨areaIndex (3,7,9),true,(1531/12500)⟩⟩,
   .regular ⟨.polynomial 31,[1, 69, 53, 72, 59, 70, 16],⟨areaIndex (3,5,8),true,(171121/1000000)⟩⟩, .regular ⟨.polynomial 32,[82, 65, 60, 85, 81, 66, 20],⟨areaIndex (0,7,8),true,(391/4000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 66, 61, 7, 6, 67, 21],⟨areaIndex (1,7,8),true,(24851/250000)⟩⟩, .regular ⟨.polynomial 12,[40, 3, 57, 84, 80, 62, 12],⟨areaIndex (3,4,7),true,(214887/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(214887/1000000)⟩, ⟨areaIndex (1,7,8),true,(24851/250000)⟩, ⟨areaIndex (0,7,8),true,(391/4000)⟩,
   ⟨areaIndex (3,5,8),true,(171121/1000000)⟩, ⟨areaIndex (3,7,9),true,(1531/12500)⟩, ⟨areaIndex (3,5,7),true,(45247/250000)⟩,
   ⟨areaIndex (1,2,3),true,(3093/25000)⟩, ⟨areaIndex (0,1,9),true,(96481/1000000)⟩, ⟨areaIndex (1,3,8),true,(300759/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(357263/1000000)⟩, ⟨areaIndex (0,7,8),false,(239663/1000000)⟩, ⟨areaIndex (1,4,9),true,(694981/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[87, 57, 66, 2, 83, 63, 54],⟨areaIndex (4,7,8),true,(93487/1000000)⟩⟩, .regular ⟨.polynomial 15,[88, 57, 42, 5, 85, 60, 49],⟨areaIndex (0,7,9),true,(114813/500000)⟩⟩,
   .regular ⟨.polynomial 35,[87, 4, 65],⟨areaIndex (0,3,8),true,(227/800)⟩⟩, .regular ⟨.polynomial 17,[44, 5, 2],⟨areaIndex (0,4,7),true,(298217/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 6, 61],⟨areaIndex (0,5,7),true,(347297/1000000)⟩⟩, .regular ⟨.polynomial 37,[68, 9, 61],⟨areaIndex (3,8,9),true,(964/3125)⟩⟩,
   .regular ⟨.polynomial 38,[5, 65, 62],⟨areaIndex (4,8,9),true,(279487/1000000)⟩⟩, .support 22 ⟨areaIndex (3,8,9), areaIndex (0,3,8), areaIndex (0,3,9), (1023/1000)⟩ [1, 21] ⟨areaIndex (0,3,9),true,(180123/1000000)⟩,
   .support 23 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [2, 20] ⟨areaIndex (1,3,9),true,(9883/62500)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[64, 9, 5, 94, 102, 85],⟨areaIndex (1,3,7),true,(57867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[65, 10, 6, 95, 102, 60],⟨areaIndex (1,4,7),false,(264169/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[66, 51, 52, 8, 105, 17, 20],⟨areaIndex (1,2,8),true,(37273/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(37273/200000)⟩, ⟨areaIndex (1,4,7),false,(264169/500000)⟩, ⟨areaIndex (1,3,7),true,(57867/500000)⟩,
   ⟨areaIndex (1,3,9),true,(9883/62500)⟩, ⟨areaIndex (0,3,9),true,(180123/1000000)⟩, ⟨areaIndex (4,8,9),true,(279487/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(964/3125)⟩, ⟨areaIndex (0,5,7),true,(347297/1000000)⟩, ⟨areaIndex (0,4,7),true,(298217/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(227/800)⟩, ⟨areaIndex (0,7,9),true,(114813/500000)⟩, ⟨areaIndex (4,7,8),true,(93487/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[67, 52, 53, 9, 19, 3, 23],⟨areaIndex (1,8,9),true,(306921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[67, 18, 8, 98, 102, 84],⟨areaIndex (2,3,7),true,(25499/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[63, 7, 1, 87, 107, 69, 6],⟨areaIndex (0,3,8),false,(421203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[64, 8, 2, 88, 107, 96],⟨areaIndex (0,4,8),true,(669/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[65, 9, 3, 89, 23, 68],⟨areaIndex (0,8,9),false,(481503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[66, 10, 4, 90, 67, 8],⟨areaIndex (1,3,8),false,(494931/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 74],⟨areaIndex (0,4,9),true,(436/625)⟩⟩, .regular ⟨.polynomial 25,[20, 75],⟨areaIndex (1,4,9),true,(349627/500000)⟩⟩,
   .regular ⟨.polynomial 39,[75, 17, 4],⟨areaIndex (3,4,8),false,(223771/500000)⟩⟩, .regular ⟨.polynomial 26,[6, 106, 84],⟨areaIndex (0,7,8),false,(235203/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 95, 90],⟨areaIndex (1,2,4),true,(74473/200000)⟩⟩, .regular ⟨.polynomial 28,[13, 24, 86],⟨areaIndex (1,3,8),true,(154069/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(154069/500000)⟩, ⟨areaIndex (1,2,4),true,(74473/200000)⟩, ⟨areaIndex (0,7,8),false,(235203/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(223771/500000)⟩, ⟨areaIndex (1,4,9),true,(349627/500000)⟩, ⟨areaIndex (0,4,9),true,(436/625)⟩,
   ⟨areaIndex (1,3,8),false,(494931/1000000)⟩, ⟨areaIndex (0,8,9),false,(481503/1000000)⟩, ⟨areaIndex (0,4,8),true,(669/6250)⟩,
   ⟨areaIndex (0,3,8),false,(421203/1000000)⟩, ⟨areaIndex (2,3,7),true,(25499/200000)⟩, ⟨areaIndex (1,8,9),true,(306921/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[10, 91, 87],⟨areaIndex (2,3,8),true,(62699/200000)⟩⟩, .regular ⟨.polynomial 4,[119, 5, 117, 102, 76],⟨areaIndex (0,1,9),true,(96993/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 17, 103, 102, 75],⟨areaIndex (1,2,3),true,(138669/1000000)⟩⟩, .regular ⟨.polynomial 41,[120, 21, 24, 18, 9],⟨areaIndex (0,3,9),true,(184871/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[114, 91, 113, 31, 13],⟨areaIndex (3,5,7),true,(38203/200000)⟩⟩, .regular ⟨.polynomial 6,[121, 22, 10, 102, 78],⟨areaIndex (0,4,8),true,(13427/125000)⟩⟩,
   .regular ⟨.polynomial 30,[115, 86, 28, 93, 8],⟨areaIndex (3,7,9),true,(127567/1000000)⟩⟩, .regular ⟨.polynomial 42,[28, 24, 1, 25, 14],⟨areaIndex (3,4,8),true,(233519/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[121, 105, 7, 124, 29, 9, 82],⟨areaIndex (0,2,8),true,(5849/31250)⟩⟩, .regular ⟨.polynomial 31,[4, 106, 90, 109, 96, 107, 22],⟨areaIndex (3,5,8),true,(11217/62500)⟩⟩,
   .regular ⟨.polynomial 32,[119, 102, 97, 122, 31, 103, 57],⟨areaIndex (0,7,8),true,(49181/500000)⟩⟩, .regular ⟨.polynomial 33,[25, 103, 98, 12, 11, 104, 58],⟨areaIndex (1,7,8),true,(6419/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(6419/62500)⟩, ⟨areaIndex (0,7,8),true,(49181/500000)⟩, ⟨areaIndex (3,5,8),true,(11217/62500)⟩,
   ⟨areaIndex (0,2,8),true,(5849/31250)⟩, ⟨areaIndex (3,4,8),true,(233519/1000000)⟩, ⟨areaIndex (3,7,9),true,(127567/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(13427/125000)⟩, ⟨areaIndex (3,5,7),true,(38203/200000)⟩, ⟨areaIndex (0,3,9),true,(184871/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(138669/1000000)⟩, ⟨areaIndex (0,1,9),true,(96993/1000000)⟩, ⟨areaIndex (2,3,8),true,(62699/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[6, 5, 29, 121, 17, 99, 19],⟨areaIndex (3,4,7),true,(217177/1000000)⟩⟩, .regular ⟨.polynomial 34,[124, 94, 103, 2, 120, 100, 91],⟨areaIndex (4,7,8),true,(5847/62500)⟩⟩,
   .regular ⟨.polynomial 15,[125, 94, 8, 7, 35, 97, 17],⟨areaIndex (0,7,9),true,(46759/200000)⟩⟩, .regular ⟨.polynomial 35,[124, 4, 102],⟨areaIndex (0,3,8),true,(142181/500000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 5, 2],⟨areaIndex (0,4,7),true,(29933/100000)⟩⟩, .regular ⟨.polynomial 36,[56, 6, 98],⟨areaIndex (0,5,7),true,(347909/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[105, 11, 98],⟨areaIndex (3,8,9),true,(313567/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 102, 99],⟨areaIndex (4,8,9),true,(4368/15625)⟩⟩,
   .support 23 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 26] ⟨areaIndex (1,3,9),true,(80931/500000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[100, 8, 4, 130, 138, 121],⟨areaIndex (1,3,7),true,(116147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[101, 9, 5, 131, 138, 96],⟨areaIndex (1,4,7),false,(105127/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[102, 15, 17, 7, 141, 20, 24],⟨areaIndex (1,2,8),true,(48403/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(48403/250000)⟩, ⟨areaIndex (1,4,7),false,(105127/200000)⟩, ⟨areaIndex (1,3,7),true,(116147/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(80931/500000)⟩, ⟨areaIndex (4,8,9),true,(4368/15625)⟩, ⟨areaIndex (3,8,9),true,(313567/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(347909/1000000)⟩, ⟨areaIndex (0,4,7),true,(29933/100000)⟩, ⟨areaIndex (0,3,8),true,(142181/500000)⟩,
   ⟨areaIndex (0,7,9),true,(46759/200000)⟩, ⟨areaIndex (4,7,8),true,(5847/62500)⟩, ⟨areaIndex (3,4,7),true,(217177/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[103, 16, 18, 8, 22, 3, 28],⟨areaIndex (1,8,9),true,(309591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[103, 20, 7, 134, 138, 120],⟨areaIndex (2,3,7),true,(2039/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[99, 6, 1, 123, 143, 105, 22],⟨areaIndex (0,3,8),false,(84127/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[100, 7, 2, 124, 143, 32],⟨areaIndex (0,4,8),true,(3357/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[101, 8, 3, 125, 26, 104],⟨areaIndex (0,8,9),false,(481271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[102, 9, 4, 126, 103, 8],⟨areaIndex (1,3,8),false,(494477/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 110],⟨areaIndex (0,4,9),true,(174553/250000)⟩⟩, .regular ⟨.polynomial 25,[19, 111],⟨areaIndex (1,4,9),true,(351277/500000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 4, 124],⟨areaIndex (0,2,4),true,(48449/125000)⟩⟩, .regular ⟨.polynomial 39,[112, 17, 5],⟨areaIndex (3,4,8),false,(223273/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 143, 121],⟨areaIndex (0,7,8),false,(46927/200000)⟩⟩, .regular ⟨.polynomial 27,[11, 132, 127],⟨areaIndex (1,2,4),true,(94903/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(94903/250000)⟩, ⟨areaIndex (0,7,8),false,(46927/200000)⟩, ⟨areaIndex (3,4,8),false,(223273/500000)⟩,
   ⟨areaIndex (0,2,4),true,(48449/125000)⟩, ⟨areaIndex (1,4,9),true,(351277/500000)⟩, ⟨areaIndex (0,4,9),true,(174553/250000)⟩,
   ⟨areaIndex (1,3,8),false,(494477/1000000)⟩, ⟨areaIndex (0,8,9),false,(481271/1000000)⟩, ⟨areaIndex (0,4,8),true,(3357/31250)⟩,
   ⟨areaIndex (0,3,8),false,(84127/200000)⟩, ⟨areaIndex (2,3,7),true,(2039/15625)⟩, ⟨areaIndex (1,8,9),true,(309591/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[14, 24, 123],⟨areaIndex (1,3,8),true,(311851/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 128, 124],⟨areaIndex (2,3,8),true,(19781/62500)⟩⟩,
   .regular ⟨.polynomial 4,[156, 6, 154, 139, 113],⟨areaIndex (0,1,9),true,(97389/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 18, 140, 139, 112],⟨areaIndex (1,2,3),true,(2831/20000)⟩⟩,
   .regular ⟨.polynomial 41,[157, 21, 24, 19, 10],⟨areaIndex (0,3,9),true,(188939/1000000)⟩⟩, .regular ⟨.polynomial 29,[151, 128, 150, 31, 14],⟨areaIndex (3,5,7),true,(193119/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[158, 22, 11, 139, 115],⟨areaIndex (0,4,8),true,(3359/31250)⟩⟩, .regular ⟨.polynomial 30,[152, 123, 28, 130, 8],⟨areaIndex (3,7,9),true,(16191/125000)⟩⟩,
   .regular ⟨.polynomial 42,[28, 24, 1, 25, 15],⟨areaIndex (3,4,8),true,(235207/1000000)⟩⟩, .regular ⟨.polynomial 43,[158, 142, 7, 161, 29, 9, 119],⟨areaIndex (0,2,8),true,(95073/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 143, 127, 146, 133, 144, 23],⟨areaIndex (3,5,8),true,(180767/1000000)⟩⟩, .regular ⟨.polynomial 32,[156, 139, 134, 14, 31, 140, 94],⟨areaIndex (0,7,8),true,(98669/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(98669/1000000)⟩, ⟨areaIndex (3,5,8),true,(180767/1000000)⟩, ⟨areaIndex (0,2,8),true,(95073/500000)⟩,
   ⟨areaIndex (3,4,8),true,(235207/1000000)⟩, ⟨areaIndex (3,7,9),true,(16191/125000)⟩, ⟨areaIndex (0,4,8),true,(3359/31250)⟩,
   ⟨areaIndex (3,5,7),true,(193119/1000000)⟩, ⟨areaIndex (0,3,9),true,(188939/1000000)⟩, ⟨areaIndex (1,2,3),true,(2831/20000)⟩,
   ⟨areaIndex (0,1,9),true,(97389/1000000)⟩, ⟨areaIndex (2,3,8),true,(19781/62500)⟩, ⟨areaIndex (1,3,8),true,(311851/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[26, 140, 135, 12, 11, 141, 95],⟨areaIndex (1,7,8),true,(104171/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 5, 29, 158, 18, 136, 20],⟨areaIndex (3,4,7),true,(21787/100000)⟩⟩,
   .regular ⟨.polynomial 34,[161, 131, 140, 2, 157, 137, 128],⟨areaIndex (4,7,8),true,(5849/62500)⟩⟩, .regular ⟨.polynomial 15,[162, 131, 8, 7, 35, 134, 17],⟨areaIndex (0,7,9),true,(234937/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[161, 4, 139],⟨areaIndex (0,3,8),true,(284669/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 5, 2],⟨areaIndex (0,4,7),true,(299741/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[93, 6, 135],⟨areaIndex (0,5,7),true,(43527/125000)⟩⟩, .regular ⟨.polynomial 37,[142, 11, 135],⟨areaIndex (3,8,9),true,(39441/125000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 139, 136],⟨areaIndex (4,8,9),true,(8737/31250)⟩⟩, .support 23 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 27] ⟨areaIndex (1,3,9),true,(81507/500000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[137, 8, 4, 167, 175, 158],⟨areaIndex (1,3,7),true,(7267/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[138, 9, 5, 168, 175, 133],⟨areaIndex (1,4,7),false,(524817/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(524817/1000000)⟩, ⟨areaIndex (1,3,7),true,(7267/62500)⟩, ⟨areaIndex (1,3,9),true,(81507/500000)⟩,
   ⟨areaIndex (4,8,9),true,(8737/31250)⟩, ⟨areaIndex (3,8,9),true,(39441/125000)⟩, ⟨areaIndex (0,5,7),true,(43527/125000)⟩,
   ⟨areaIndex (0,4,7),true,(299741/1000000)⟩, ⟨areaIndex (0,3,8),true,(284669/1000000)⟩, ⟨areaIndex (0,7,9),true,(234937/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(5849/62500)⟩, ⟨areaIndex (3,4,7),true,(21787/100000)⟩, ⟨areaIndex (1,7,8),true,(104171/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[139, 15, 17, 7, 178, 20, 24],⟨areaIndex (1,2,8),true,(49137/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[140, 16, 18, 8, 22, 3, 29],⟨areaIndex (1,8,9),true,(4864/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[140, 20, 7, 171, 175, 157],⟨areaIndex (2,3,7),true,(65563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[136, 6, 1, 160, 180, 142, 22],⟨areaIndex (0,3,8),false,(210087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[137, 7, 2, 161, 180, 33],⟨areaIndex (0,4,8),true,(26873/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[138, 8, 3, 162, 26, 141],⟨areaIndex (0,8,9),false,(60139/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[139, 9, 4, 163, 140, 8],⟨areaIndex (1,3,8),false,(19773/40000)⟩⟩, .regular ⟨.polynomial 0,[19, 147],⟨areaIndex (0,4,9),true,(698519/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 148],⟨areaIndex (1,4,9),true,(704021/1000000)⟩⟩, .regular ⟨.polynomial 44,[23, 4, 161],⟨areaIndex (0,2,4),true,(195319/500000)⟩⟩,
   .regular ⟨.polynomial 39,[149, 17, 5],⟨areaIndex (3,4,8),false,(446171/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 180, 158],⟨areaIndex (0,7,8),false,(117087/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(117087/500000)⟩, ⟨areaIndex (3,4,8),false,(446171/1000000)⟩, ⟨areaIndex (0,2,4),true,(195319/500000)⟩,
   ⟨areaIndex (1,4,9),true,(704021/1000000)⟩, ⟨areaIndex (0,4,9),true,(698519/1000000)⟩, ⟨areaIndex (1,3,8),false,(19773/40000)⟩,
   ⟨areaIndex (0,8,9),false,(60139/125000)⟩, ⟨areaIndex (0,4,8),true,(26873/250000)⟩, ⟨areaIndex (0,3,8),false,(210087/500000)⟩,
   ⟨areaIndex (2,3,7),true,(65563/500000)⟩, ⟨areaIndex (1,8,9),true,(4864/15625)⟩, ⟨areaIndex (1,2,8),true,(49137/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[11, 169, 164],⟨areaIndex (1,2,4),true,(95637/250000)⟩⟩, .regular ⟨.polynomial 28,[14, 24, 160],⟨areaIndex (1,3,8),true,(313443/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 165, 161],⟨areaIndex (2,3,8),true,(158563/500000)⟩⟩, .regular ⟨.polynomial 4,[193, 6, 191, 176, 150],⟨areaIndex (0,1,9),true,(19513/200000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 18, 177, 176, 149],⟨areaIndex (1,2,3),true,(142579/1000000)⟩⟩, .regular ⟨.polynomial 41,[194, 21, 24, 19, 10],⟨areaIndex (0,3,9),true,(4759/25000)⟩⟩,
   .regular ⟨.polynomial 29,[188, 165, 187, 31, 14],⟨areaIndex (3,5,7),true,(96809/500000)⟩⟩, .regular ⟨.polynomial 6,[195, 22, 11, 176, 152],⟨areaIndex (0,4,8),true,(26881/250000)⟩⟩,
   .regular ⟨.polynomial 30,[189, 160, 28, 167, 8],⟨areaIndex (3,7,9),true,(130237/1000000)⟩⟩, .regular ⟨.polynomial 42,[28, 24, 1, 25, 15],⟨areaIndex (3,4,8),true,(29493/125000)⟩⟩,
   .regular ⟨.polynomial 43,[195, 179, 7, 198, 29, 9, 156],⟨areaIndex (0,2,8),true,(191307/1000000)⟩⟩, .regular ⟨.polynomial 31,[4, 180, 164, 183, 170, 181, 23],⟨areaIndex (3,5,8),true,(90569/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(90569/500000)⟩, ⟨areaIndex (0,2,8),true,(191307/1000000)⟩, ⟨areaIndex (3,4,8),true,(29493/125000)⟩,
   ⟨areaIndex (3,7,9),true,(130237/1000000)⟩, ⟨areaIndex (0,4,8),true,(26881/250000)⟩, ⟨areaIndex (3,5,7),true,(96809/500000)⟩,
   ⟨areaIndex (0,3,9),true,(4759/25000)⟩, ⟨areaIndex (1,2,3),true,(142579/1000000)⟩, ⟨areaIndex (0,1,9),true,(19513/200000)⟩,
   ⟨areaIndex (2,3,8),true,(158563/500000)⟩, ⟨areaIndex (1,3,8),true,(313443/1000000)⟩, ⟨areaIndex (1,2,4),true,(95637/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[193, 176, 171, 14, 31, 177, 131],⟨areaIndex (0,7,8),true,(49551/500000)⟩⟩, .regular ⟨.polynomial 33,[26, 177, 172, 12, 11, 178, 132],⟨areaIndex (1,7,8),true,(104771/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 5, 29, 195, 18, 173, 20],⟨areaIndex (3,4,7),true,(3409/15625)⟩⟩, .regular ⟨.polynomial 34,[198, 168, 177, 2, 194, 174, 165],⟨areaIndex (4,7,8),true,(9363/100000)⟩⟩,
   .regular ⟨.polynomial 15,[199, 168, 8, 7, 35, 171, 17],⟨areaIndex (0,7,9),true,(11769/50000)⟩⟩, .regular ⟨.polynomial 35,[198, 4, 176],⟨areaIndex (0,3,8),true,(142551/500000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 5, 2],⟨areaIndex (0,4,7),true,(9383/31250)⟩⟩, .regular ⟨.polynomial 36,[130, 6, 172],⟨areaIndex (0,5,7),true,(348649/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[179, 11, 172],⟨areaIndex (3,8,9),true,(316237/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 176, 173],⟨areaIndex (4,8,9),true,(27963/100000)⟩⟩,
   .support 23 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 27] ⟨areaIndex (1,3,9),true,(163427/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[174, 8, 4, 204, 212, 195],⟨areaIndex (1,3,7),true,(116327/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(116327/1000000)⟩, ⟨areaIndex (1,3,9),true,(163427/1000000)⟩, ⟨areaIndex (4,8,9),true,(27963/100000)⟩,
   ⟨areaIndex (3,8,9),true,(316237/1000000)⟩, ⟨areaIndex (0,5,7),true,(348649/1000000)⟩, ⟨areaIndex (0,4,7),true,(9383/31250)⟩,
   ⟨areaIndex (0,3,8),true,(142551/500000)⟩, ⟨areaIndex (0,7,9),true,(11769/50000)⟩, ⟨areaIndex (4,7,8),true,(9363/100000)⟩,
   ⟨areaIndex (3,4,7),true,(3409/15625)⟩, ⟨areaIndex (1,7,8),true,(104771/1000000)⟩, ⟨areaIndex (0,7,8),true,(49551/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[175, 9, 5, 205, 212, 170],⟨areaIndex (1,4,7),false,(65557/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[176, 15, 17, 7, 215, 20, 24],⟨areaIndex (1,2,8),true,(197829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[177, 16, 18, 8, 22, 3, 29],⟨areaIndex (1,8,9),true,(312257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[177, 20, 7, 208, 212, 194],⟨areaIndex (2,3,7),true,(5251/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[173, 6, 1, 197, 217, 179, 22],⟨areaIndex (0,3,8),false,(16799/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[174, 7, 2, 198, 217, 33],⟨areaIndex (0,4,8),true,(10753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[175, 8, 3, 199, 26, 178],⟨areaIndex (0,8,9),false,(240503/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[176, 9, 4, 200, 177, 8],⟨areaIndex (1,3,8),false,(123559/250000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 184],⟨areaIndex (0,4,9),true,(87369/125000)⟩⟩, .regular ⟨.polynomial 25,[19, 185],⟨areaIndex (1,4,9),true,(704621/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 4, 198],⟨areaIndex (0,2,4),true,(391837/1000000)⟩⟩, .regular ⟨.polynomial 39,[186, 17, 5],⟨areaIndex (3,4,8),false,(4457/10000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(4457/10000)⟩, ⟨areaIndex (0,2,4),true,(391837/1000000)⟩, ⟨areaIndex (1,4,9),true,(704621/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(87369/125000)⟩, ⟨areaIndex (1,3,8),false,(123559/250000)⟩, ⟨areaIndex (0,8,9),false,(240503/500000)⟩,
   ⟨areaIndex (0,4,8),true,(10753/100000)⟩, ⟨areaIndex (0,3,8),false,(16799/40000)⟩, ⟨areaIndex (2,3,7),true,(5251/40000)⟩,
   ⟨areaIndex (1,8,9),true,(312257/1000000)⟩, ⟨areaIndex (1,2,8),true,(197829/1000000)⟩, ⟨areaIndex (1,4,7),false,(65557/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[7, 217, 195],⟨areaIndex (0,7,8),false,(9359/40000)⟩⟩, .regular ⟨.polynomial 27,[11, 206, 201],⟨areaIndex (1,2,4),true,(383829/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 24, 197],⟨areaIndex (1,3,8),true,(157049/500000)⟩⟩, .regular ⟨.polynomial 40,[11, 202, 198],⟨areaIndex (2,3,8),true,(12691/40000)⟩⟩,
   .regular ⟨.polynomial 4,[230, 6, 228, 213, 187],⟨areaIndex (0,1,9),true,(97637/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 18, 214, 213, 186],⟨areaIndex (1,2,3),true,(142991/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[231, 21, 24, 19, 10],⟨areaIndex (0,3,9),true,(11937/62500)⟩⟩, .regular ⟨.polynomial 29,[225, 202, 224, 31, 14],⟨areaIndex (3,5,7),true,(3028/15625)⟩⟩,
   .regular ⟨.polynomial 6,[232, 22, 11, 213, 189],⟨areaIndex (0,4,8),true,(4303/40000)⟩⟩, .regular ⟨.polynomial 30,[226, 197, 28, 204, 8],⟨areaIndex (3,7,9),true,(130523/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[28, 24, 1, 25, 15],⟨areaIndex (3,4,8),true,(236467/1000000)⟩⟩, .regular ⟨.polynomial 43,[232, 216, 7, 235, 29, 9, 193],⟨areaIndex (0,2,8),true,(191929/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(191929/1000000)⟩, ⟨areaIndex (3,4,8),true,(236467/1000000)⟩, ⟨areaIndex (3,7,9),true,(130523/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(4303/40000)⟩, ⟨areaIndex (3,5,7),true,(3028/15625)⟩, ⟨areaIndex (0,3,9),true,(11937/62500)⟩,
   ⟨areaIndex (1,2,3),true,(142991/1000000)⟩, ⟨areaIndex (0,1,9),true,(97637/1000000)⟩, ⟨areaIndex (2,3,8),true,(12691/40000)⟩,
   ⟨areaIndex (1,3,8),true,(157049/500000)⟩, ⟨areaIndex (1,2,4),true,(383829/1000000)⟩, ⟨areaIndex (0,7,8),false,(9359/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[4, 217, 201, 220, 207, 218, 23],⟨areaIndex (3,5,8),true,(181293/1000000)⟩⟩, .regular ⟨.polynomial 32,[230, 213, 208, 14, 31, 214, 168],⟨areaIndex (0,7,8),true,(6207/62500)⟩⟩,
   .regular ⟨.polynomial 33,[26, 214, 209, 12, 11, 215, 169],⟨areaIndex (1,7,8),true,(26257/250000)⟩⟩, .regular ⟨.polynomial 12,[6, 5, 29, 232, 18, 210, 20],⟨areaIndex (3,4,7),true,(109197/500000)⟩⟩,
   .regular ⟨.polynomial 34,[235, 205, 214, 2, 231, 211, 202],⟨areaIndex (4,7,8),true,(23413/250000)⟩⟩, .regular ⟨.polynomial 15,[236, 205, 8, 7, 35, 208, 17],⟨areaIndex (0,7,9),true,(235803/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[235, 4, 213],⟨areaIndex (0,3,8),true,(4458/15625)⟩⟩, .regular ⟨.polynomial 17,[10, 5, 2],⟨areaIndex (0,4,7),true,(300539/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[167, 6, 209],⟨areaIndex (0,5,7),true,(348859/1000000)⟩⟩, .regular ⟨.polynomial 37,[216, 11, 209],⟨areaIndex (3,8,9),true,(316523/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 213, 210],⟨areaIndex (4,8,9),true,(69913/250000)⟩⟩, .support 23 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 27] ⟨areaIndex (1,3,9),true,(163603/1000000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(163603/1000000)⟩, ⟨areaIndex (4,8,9),true,(69913/250000)⟩, ⟨areaIndex (3,8,9),true,(316523/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(348859/1000000)⟩, ⟨areaIndex (0,4,7),true,(300539/1000000)⟩, ⟨areaIndex (0,3,8),true,(4458/15625)⟩,
   ⟨areaIndex (0,7,9),true,(235803/1000000)⟩, ⟨areaIndex (4,7,8),true,(23413/250000)⟩, ⟨areaIndex (3,4,7),true,(109197/500000)⟩,
   ⟨areaIndex (1,7,8),true,(26257/250000)⟩, ⟨areaIndex (0,7,8),true,(6207/62500)⟩, ⟨areaIndex (3,5,8),true,(181293/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[211, 8, 4, 241, 249, 232],⟨areaIndex (1,3,7),true,(116367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[212, 9, 5, 242, 249, 207],⟨areaIndex (1,4,7),false,(524199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[213, 15, 17, 7, 252, 20, 24],⟨areaIndex (1,2,8),true,(198393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[214, 16, 18, 8, 22, 3, 29],⟨areaIndex (1,8,9),true,(156339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[214, 20, 7, 245, 249, 231],⟨areaIndex (2,3,7),true,(131327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[210, 6, 1, 234, 254, 216, 22],⟨areaIndex (0,3,8),false,(104971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[211, 7, 2, 235, 254, 33],⟨areaIndex (0,4,8),true,(53789/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[212, 8, 3, 236, 26, 215],⟨areaIndex (0,8,9),false,(480959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[213, 9, 4, 237, 214, 8],⟨areaIndex (1,3,8),false,(123549/250000)⟩⟩, .regular ⟨.polynomial 0,[19, 221],⟨areaIndex (0,4,9),true,(349581/500000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 222],⟨areaIndex (1,4,9),true,(352439/500000)⟩⟩, .regular ⟨.polynomial 44,[23, 4, 235],⟨areaIndex (0,2,4),true,(392507/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(392507/1000000)⟩, ⟨areaIndex (1,4,9),true,(352439/500000)⟩, ⟨areaIndex (0,4,9),true,(349581/500000)⟩,
   ⟨areaIndex (1,3,8),false,(123549/250000)⟩, ⟨areaIndex (0,8,9),false,(480959/1000000)⟩, ⟨areaIndex (0,4,8),true,(53789/500000)⟩,
   ⟨areaIndex (0,3,8),false,(104971/250000)⟩, ⟨areaIndex (2,3,7),true,(131327/1000000)⟩, ⟨areaIndex (1,8,9),true,(156339/500000)⟩,
   ⟨areaIndex (1,2,8),true,(198393/1000000)⟩, ⟨areaIndex (1,4,7),false,(524199/1000000)⟩, ⟨areaIndex (1,3,7),true,(116367/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[223, 17, 5],⟨areaIndex (3,4,8),false,(222721/500000)⟩⟩, .regular ⟨.polynomial 26,[7, 254, 232],⟨areaIndex (0,7,8),false,(58471/250000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 243, 238],⟨areaIndex (1,2,4),true,(384393/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 24, 234],⟨areaIndex (1,3,8),true,(62879/200000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 239, 235],⟨areaIndex (2,3,8),true,(317327/1000000)⟩⟩, .regular ⟨.polynomial 4,[267, 6, 265, 250, 224],⟨areaIndex (0,1,9),true,(24417/250000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 18, 251, 250, 223],⟨areaIndex (1,2,3),true,(143171/1000000)⟩⟩, .regular ⟨.polynomial 41,[268, 21, 24, 19, 10],⟨areaIndex (0,3,9),true,(95633/500000)⟩⟩,
   .regular ⟨.polynomial 29,[262, 239, 261, 31, 14],⟨areaIndex (3,5,7),true,(48467/250000)⟩⟩, .regular ⟨.polynomial 6,[269, 22, 11, 250, 226],⟨areaIndex (0,4,8),true,(269/2500)⟩⟩,
   .regular ⟨.polynomial 30,[263, 234, 28, 241, 8],⟨areaIndex (3,7,9),true,(65371/500000)⟩⟩, .regular ⟨.polynomial 42,[28, 24, 1, 25, 15],⟨areaIndex (3,4,8),true,(118353/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(118353/500000)⟩, ⟨areaIndex (3,7,9),true,(65371/500000)⟩, ⟨areaIndex (0,4,8),true,(269/2500)⟩,
   ⟨areaIndex (3,5,7),true,(48467/250000)⟩, ⟨areaIndex (0,3,9),true,(95633/500000)⟩, ⟨areaIndex (1,2,3),true,(143171/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(24417/250000)⟩, ⟨areaIndex (2,3,8),true,(317327/1000000)⟩, ⟨areaIndex (1,3,8),true,(62879/200000)⟩,
   ⟨areaIndex (1,2,4),true,(384393/1000000)⟩, ⟨areaIndex (0,7,8),false,(58471/250000)⟩, ⟨areaIndex (3,4,8),false,(222721/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 43,[269, 253, 7, 272, 29, 9, 230],⟨areaIndex (0,2,8),true,(19221/100000)⟩⟩, .regular ⟨.polynomial 31,[4, 254, 238, 257, 244, 255, 23],⟨areaIndex (3,5,8),true,(36279/200000)⟩⟩,
   .regular ⟨.polynomial 32,[267, 250, 245, 14, 31, 251, 205],⟨areaIndex (0,7,8),true,(49713/500000)⟩⟩, .regular ⟨.polynomial 33,[26, 251, 246, 12, 11, 252, 206],⟨areaIndex (1,7,8),true,(13143/125000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 5, 29, 269, 18, 247, 20],⟨areaIndex (3,4,7),true,(54629/250000)⟩⟩, .regular ⟨.polynomial 34,[272, 242, 251, 2, 268, 248, 239],⟨areaIndex (4,7,8),true,(2927/31250)⟩⟩,
   .regular ⟨.polynomial 15,[273, 242, 8, 7, 35, 245, 17],⟨areaIndex (0,7,9),true,(236043/1000000)⟩⟩, .regular ⟨.polynomial 35,[272, 4, 250],⟨areaIndex (0,3,8),true,(142713/500000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 5, 2],⟨areaIndex (0,4,7),true,(30069/100000)⟩⟩, .regular ⟨.polynomial 36,[204, 6, 246],⟨areaIndex (0,5,7),true,(348973/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[253, 11, 246],⟨areaIndex (3,8,9),true,(158371/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 250, 247],⟨areaIndex (4,8,9),true,(17479/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(17479/62500)⟩, ⟨areaIndex (3,8,9),true,(158371/500000)⟩, ⟨areaIndex (0,5,7),true,(348973/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(30069/100000)⟩, ⟨areaIndex (0,3,8),true,(142713/500000)⟩, ⟨areaIndex (0,7,9),true,(236043/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2927/31250)⟩, ⟨areaIndex (3,4,7),true,(54629/250000)⟩, ⟨areaIndex (1,7,8),true,(13143/125000)⟩,
   ⟨areaIndex (0,7,8),true,(49713/500000)⟩, ⟨areaIndex (3,5,8),true,(36279/200000)⟩, ⟨areaIndex (0,2,8),true,(19221/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.support 23 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 27] ⟨areaIndex (1,3,9),true,(10233/62500)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[248, 8, 4, 278, 286, 269],⟨areaIndex (1,3,7),true,(116389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[249, 9, 5, 279, 286, 244],⟨areaIndex (1,4,7),false,(104811/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[250, 15, 17, 7, 289, 20, 24],⟨areaIndex (1,2,8),true,(198649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[251, 16, 18, 8, 22, 3, 29],⟨areaIndex (1,8,9),true,(156441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[251, 20, 7, 282, 286, 268],⟨areaIndex (2,3,7),true,(2627/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[247, 6, 1, 271, 291, 253, 22],⟨areaIndex (0,3,8),false,(209921/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[248, 7, 2, 272, 291, 33],⟨areaIndex (0,4,8),true,(107601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[249, 8, 3, 273, 26, 252],⟨areaIndex (0,8,9),false,(60117/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[250, 9, 4, 274, 251, 8],⟨areaIndex (1,3,8),false,(494171/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 258],⟨areaIndex (0,4,9),true,(174819/250000)⟩⟩, .regular ⟨.polynomial 25,[19, 259],⟨areaIndex (1,4,9),true,(352497/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(352497/500000)⟩, ⟨areaIndex (0,4,9),true,(174819/250000)⟩, ⟨areaIndex (1,3,8),false,(494171/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(60117/125000)⟩, ⟨areaIndex (0,4,8),true,(107601/1000000)⟩, ⟨areaIndex (0,3,8),false,(209921/500000)⟩,
   ⟨areaIndex (2,3,7),true,(2627/20000)⟩, ⟨areaIndex (1,8,9),true,(156441/500000)⟩, ⟨areaIndex (1,2,8),true,(198649/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(104811/200000)⟩, ⟨areaIndex (1,3,7),true,(116389/1000000)⟩, ⟨areaIndex (1,3,9),true,(10233/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[23, 4, 272],⟨areaIndex (0,2,4),true,(392811/1000000)⟩⟩, .regular ⟨.polynomial 39,[260, 17, 5],⟨areaIndex (3,4,8),false,(89061/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 291, 269],⟨areaIndex (0,7,8),false,(116921/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 280, 275],⟨areaIndex (1,2,4),true,(384649/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 24, 271],⟨areaIndex (1,3,8),true,(314533/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 276, 272],⟨areaIndex (2,3,8),true,(6347/20000)⟩⟩,
   .regular ⟨.polynomial 4,[304, 6, 302, 287, 261],⟨areaIndex (0,1,9),true,(97681/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 18, 288, 287, 260],⟨areaIndex (1,2,3),true,(17909/125000)⟩⟩,
   .regular ⟨.polynomial 41,[305, 21, 24, 19, 10],⟨areaIndex (0,3,9),true,(191453/1000000)⟩⟩, .regular ⟨.polynomial 29,[299, 276, 298, 31, 14],⟨areaIndex (3,5,7),true,(19391/100000)⟩⟩,
   .regular ⟨.polynomial 6,[306, 22, 11, 287, 263],⟨areaIndex (0,4,8),true,(107613/1000000)⟩⟩, .regular ⟨.polynomial 30,[300, 271, 28, 278, 8],⟨areaIndex (3,7,9),true,(130861/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(130861/1000000)⟩, ⟨areaIndex (0,4,8),true,(107613/1000000)⟩, ⟨areaIndex (3,5,7),true,(19391/100000)⟩,
   ⟨areaIndex (0,3,9),true,(191453/1000000)⟩, ⟨areaIndex (1,2,3),true,(17909/125000)⟩, ⟨areaIndex (0,1,9),true,(97681/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(6347/20000)⟩, ⟨areaIndex (1,3,8),true,(314533/1000000)⟩, ⟨areaIndex (1,2,4),true,(384649/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(116921/500000)⟩, ⟨areaIndex (3,4,8),false,(89061/200000)⟩, ⟨areaIndex (0,2,4),true,(392811/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[28, 24, 1, 25, 15],⟨areaIndex (3,4,8),true,(14803/62500)⟩⟩, .regular ⟨.polynomial 43,[306, 290, 7, 309, 29, 9, 267],⟨areaIndex (0,2,8),true,(96173/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 291, 275, 294, 281, 292, 23],⟨areaIndex (3,5,8),true,(181453/1000000)⟩⟩, .regular ⟨.polynomial 32,[304, 287, 282, 14, 31, 288, 242],⟨areaIndex (0,7,8),true,(99479/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[26, 288, 283, 12, 11, 289, 243],⟨areaIndex (1,7,8),true,(52599/500000)⟩⟩, .regular ⟨.polynomial 12,[6, 5, 29, 306, 18, 284, 20],⟨areaIndex (3,4,7),true,(218581/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[309, 279, 288, 2, 305, 285, 276],⟨areaIndex (4,7,8),true,(9367/100000)⟩⟩, .regular ⟨.polynomial 15,[310, 279, 8, 7, 35, 282, 17],⟨areaIndex (0,7,9),true,(59043/250000)⟩⟩,
   .regular ⟨.polynomial 35,[309, 4, 287],⟨areaIndex (0,3,8),true,(285479/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 5, 2],⟨areaIndex (0,4,7),true,(150381/500000)⟩⟩,
   .regular ⟨.polynomial 36,[241, 6, 283],⟨areaIndex (0,5,7),true,(174513/500000)⟩⟩, .regular ⟨.polynomial 37,[290, 11, 283],⟨areaIndex (3,8,9),true,(316861/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(316861/1000000)⟩, ⟨areaIndex (0,5,7),true,(174513/500000)⟩, ⟨areaIndex (0,4,7),true,(150381/500000)⟩,
   ⟨areaIndex (0,3,8),true,(285479/1000000)⟩, ⟨areaIndex (0,7,9),true,(59043/250000)⟩, ⟨areaIndex (4,7,8),true,(9367/100000)⟩,
   ⟨areaIndex (3,4,7),true,(218581/1000000)⟩, ⟨areaIndex (1,7,8),true,(52599/500000)⟩, ⟨areaIndex (0,7,8),true,(99479/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(181453/1000000)⟩, ⟨areaIndex (0,2,8),true,(96173/500000)⟩, ⟨areaIndex (3,4,8),true,(14803/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 38,[5, 287, 284],⟨areaIndex (4,8,9),true,(27967/100000)⟩⟩, .support 23 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 27] ⟨areaIndex (1,3,9),true,(163797/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[285, 8, 4, 315, 323, 306],⟨areaIndex (1,3,7),true,(291/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[286, 9, 5, 316, 323, 281],⟨areaIndex (1,4,7),false,(261989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[287, 15, 17, 7, 326, 20, 24],⟨areaIndex (1,2,8),true,(198769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[288, 16, 18, 8, 22, 3, 29],⟨areaIndex (1,8,9),true,(312977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[288, 20, 7, 319, 323, 305],⟨areaIndex (2,3,7),true,(65681/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[284, 6, 1, 308, 328, 290, 22],⟨areaIndex (0,3,8),false,(52477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[285, 7, 2, 309, 328, 33],⟨areaIndex (0,4,8),true,(53807/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[286, 8, 3, 310, 26, 289],⟨areaIndex (0,8,9),false,(19237/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[287, 9, 4, 311, 288, 8],⟨areaIndex (1,3,8),false,(247079/500000)⟩⟩, .regular ⟨.polynomial 0,[19, 295],⟨areaIndex (0,4,9),true,(699329/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(699329/1000000)⟩, ⟨areaIndex (1,3,8),false,(247079/500000)⟩, ⟨areaIndex (0,8,9),false,(19237/40000)⟩,
   ⟨areaIndex (0,4,8),true,(53807/500000)⟩, ⟨areaIndex (0,3,8),false,(52477/125000)⟩, ⟨areaIndex (2,3,7),true,(65681/500000)⟩,
   ⟨areaIndex (1,8,9),true,(312977/1000000)⟩, ⟨areaIndex (1,2,8),true,(198769/1000000)⟩, ⟨areaIndex (1,4,7),false,(261989/500000)⟩,
   ⟨areaIndex (1,3,7),true,(291/2500)⟩, ⟨areaIndex (1,3,9),true,(163797/1000000)⟩, ⟨areaIndex (4,8,9),true,(27967/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 25,[19, 296],⟨areaIndex (1,4,9),true,(88131/125000)⟩⟩, .regular ⟨.polynomial 44,[23, 4, 309],⟨areaIndex (0,2,4),true,(1228/3125)⟩⟩,
   .regular ⟨.polynomial 39,[297, 17, 5],⟨areaIndex (3,4,8),false,(445239/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 328, 306],⟨areaIndex (0,7,8),false,(29227/125000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 317, 312],⟨areaIndex (1,2,4),true,(384769/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 24, 308],⟨areaIndex (1,3,8),true,(157299/500000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 313, 309],⟨areaIndex (2,3,8),true,(158681/500000)⟩⟩, .regular ⟨.polynomial 4,[341, 6, 339, 324, 298],⟨areaIndex (0,1,9),true,(12211/125000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 18, 325, 324, 297],⟨areaIndex (1,2,3),true,(35831/250000)⟩⟩, .regular ⟨.polynomial 41,[342, 21, 24, 19, 10],⟨areaIndex (0,3,9),true,(2993/15625)⟩⟩,
   .regular ⟨.polynomial 29,[336, 313, 335, 31, 14],⟨areaIndex (3,5,7),true,(38787/200000)⟩⟩, .regular ⟨.polynomial 6,[343, 22, 11, 324, 300],⟨areaIndex (0,4,8),true,(107619/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(107619/1000000)⟩, ⟨areaIndex (3,5,7),true,(38787/200000)⟩, ⟨areaIndex (0,3,9),true,(2993/15625)⟩,
   ⟨areaIndex (1,2,3),true,(35831/250000)⟩, ⟨areaIndex (0,1,9),true,(12211/125000)⟩, ⟨areaIndex (2,3,8),true,(158681/500000)⟩,
   ⟨areaIndex (1,3,8),true,(157299/500000)⟩, ⟨areaIndex (1,2,4),true,(384769/1000000)⟩, ⟨areaIndex (0,7,8),false,(29227/125000)⟩,
   ⟨areaIndex (3,4,8),false,(445239/1000000)⟩, ⟨areaIndex (0,2,4),true,(1228/3125)⟩, ⟨areaIndex (1,4,9),true,(88131/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 30,[337, 308, 28, 315, 8],⟨areaIndex (3,7,9),true,(130927/1000000)⟩⟩, .regular ⟨.polynomial 42,[28, 24, 1, 25, 15],⟨areaIndex (3,4,8),true,(118459/500000)⟩⟩,
   .regular ⟨.polynomial 43,[343, 327, 7, 346, 29, 9, 304],⟨areaIndex (0,2,8),true,(19241/100000)⟩⟩, .regular ⟨.polynomial 31,[4, 328, 312, 331, 318, 329, 23],⟨areaIndex (3,5,8),true,(45371/250000)⟩⟩,
   .regular ⟨.polynomial 32,[341, 324, 319, 14, 31, 325, 279],⟨areaIndex (0,7,8),true,(49753/500000)⟩⟩, .regular ⟨.polynomial 33,[26, 325, 320, 12, 11, 326, 280],⟨areaIndex (1,7,8),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 5, 29, 343, 18, 321, 20],⟨areaIndex (3,4,7),true,(109307/500000)⟩⟩, .regular ⟨.polynomial 34,[346, 316, 325, 2, 342, 322, 313],⟨areaIndex (4,7,8),true,(11709/125000)⟩⟩,
   .regular ⟨.polynomial 15,[347, 316, 8, 7, 35, 319, 17],⟨areaIndex (0,7,9),true,(59059/250000)⟩⟩, .regular ⟨.polynomial 45,[6, 9, 329],⟨areaIndex (0,2,4),true,(393029/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[347, 5, 325],⟨areaIndex (0,3,8),true,(142753/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 6, 3],⟨areaIndex (0,4,7),true,(300797/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(300797/1000000)⟩, ⟨areaIndex (0,3,8),true,(142753/500000)⟩, ⟨areaIndex (0,2,4),true,(393029/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(59059/250000)⟩, ⟨areaIndex (4,7,8),true,(11709/125000)⟩, ⟨areaIndex (3,4,7),true,(109307/500000)⟩,
   ⟨areaIndex (1,7,8),true,(105223/1000000)⟩, ⟨areaIndex (0,7,8),true,(49753/500000)⟩, ⟨areaIndex (3,5,8),true,(45371/250000)⟩,
   ⟨areaIndex (0,2,8),true,(19241/100000)⟩, ⟨areaIndex (3,4,8),true,(118459/500000)⟩, ⟨areaIndex (3,7,9),true,(130927/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 37,[327, 11, 320],⟨areaIndex (3,8,9),true,(316927/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 324, 321],⟨areaIndex (4,8,9),true,(34959/125000)⟩⟩,
   .support 23 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 27] ⟨areaIndex (1,3,9),true,(40959/250000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[322, 8, 3, 352, 359, 317],⟨areaIndex (1,4,7),false,(523939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[323, 14, 16, 5, 362, 19, 23],⟨areaIndex (1,2,8),true,(99413/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[324, 15, 17, 6, 21, 2, 28],⟨areaIndex (1,8,9),true,(4891/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[325, 16, 18, 7, 325],⟨areaIndex (3,4,8),false,(445207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[35, 334, 14, 356, 357, 15],⟨areaIndex (3,5,7),true,(96971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[321, 6, 2, 345, 365, 327, 22],⟨areaIndex (0,3,8),false,(419803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[322, 7, 3, 346, 25, 325],⟨areaIndex (0,8,9),false,(480921/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[17, 330],⟨areaIndex (0,4,9),true,(174839/250000)⟩⟩, .regular ⟨.polynomial 25,[17, 331],⟨areaIndex (1,4,9),true,(705073/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(705073/1000000)⟩, ⟨areaIndex (0,4,9),true,(174839/250000)⟩, ⟨areaIndex (0,8,9),false,(480921/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(419803/1000000)⟩, ⟨areaIndex (3,5,7),true,(96971/500000)⟩, ⟨areaIndex (3,4,8),false,(445207/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(4891/15625)⟩, ⟨areaIndex (1,2,8),true,(99413/500000)⟩, ⟨areaIndex (1,4,7),false,(523939/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(40959/250000)⟩, ⟨areaIndex (4,8,9),true,(34959/125000)⟩, ⟨areaIndex (3,8,9),true,(316927/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[3, 361, 339],⟨areaIndex (0,7,8),false,(233803/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 350, 345],⟨areaIndex (1,2,4),true,(192413/500000)⟩⟩,
   .regular ⟨.polynomial 46,[367, 6, 363, 349, 332],⟨areaIndex (2,3,7),true,(32843/250000)⟩⟩, .regular ⟨.polynomial 29,[365, 342, 364, 23, 6],⟨areaIndex (3,5,7),true,(48487/250000)⟩⟩,
   .regular ⟨.polynomial 6,[372, 14, 5, 353, 329],⟨areaIndex (0,4,8),true,(53811/500000)⟩⟩, .regular ⟨.polynomial 30,[366, 337, 20, 344, 4],⟨areaIndex (3,7,9),true,(1637/12500)⟩⟩,
   .regular ⟨.polynomial 31,[2, 355, 339, 358, 345, 356, 14],⟨areaIndex (3,5,8),true,(363/2000)⟩⟩, .regular ⟨.polynomial 32,[368, 351, 346, 21, 20, 352, 306],⟨areaIndex (0,7,8),true,(49759/500000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 2, 18, 369, 9, 347, 10],⟨areaIndex (3,4,7),true,(21863/100000)⟩⟩, .regular ⟨.polynomial 34,[372, 342, 351, 1, 368, 348, 339],⟨areaIndex (4,7,8),true,(46837/500000)⟩⟩,
   .regular ⟨.polynomial 15,[373, 342, 5, 4, 23, 345, 15],⟨areaIndex (0,7,9),true,(59067/250000)⟩⟩, .regular ⟨.polynomial 35,[372, 3, 350],⟨areaIndex (0,3,8),true,(142759/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(142759/500000)⟩, ⟨areaIndex (0,7,9),true,(59067/250000)⟩, ⟨areaIndex (4,7,8),true,(46837/500000)⟩,
   ⟨areaIndex (3,4,7),true,(21863/100000)⟩, ⟨areaIndex (0,7,8),true,(49759/500000)⟩, ⟨areaIndex (3,5,8),true,(363/2000)⟩,
   ⟨areaIndex (3,7,9),true,(1637/12500)⟩, ⟨areaIndex (0,4,8),true,(53811/500000)⟩, ⟨areaIndex (3,5,7),true,(48487/250000)⟩,
   ⟨areaIndex (2,3,7),true,(32843/250000)⟩, ⟨areaIndex (1,2,4),true,(192413/500000)⟩, ⟨areaIndex (0,7,8),false,(233803/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 47,[9, 357, 3],⟨areaIndex (2,3,4),true,(221501/500000)⟩⟩, .regular ⟨.polynomial 37,[352, 7, 345],⟨areaIndex (3,8,9),true,(1981/6250)⟩⟩,
   .regular ⟨.polynomial 38,[4, 349, 346],⟨areaIndex (4,8,9),true,(139837/500000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,5),false,(278499/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(278499/500000)⟩, ⟨areaIndex (4,8,9),true,(139837/500000)⟩, ⟨areaIndex (3,8,9),true,(1981/6250)⟩,
   ⟨areaIndex (2,3,4),true,(221501/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(142759/500000)⟩, ⟨areaIndex (0,4,9),true,(174839/250000)⟩, ⟨areaIndex (0,7,8),true,(49759/500000)⟩,
   ⟨areaIndex (0,7,9),true,(59067/250000)⟩, ⟨areaIndex (1,2,4),true,(192413/500000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(705073/1000000)⟩, ⟨areaIndex (2,4,5),false,(278499/500000)⟩,
   ⟨areaIndex (3,4,7),true,(21863/100000)⟩, ⟨areaIndex (3,5,8),true,(363/2000)⟩, ⟨areaIndex (3,7,9),true,(1637/12500)⟩,
   ⟨areaIndex (3,8,9),true,(1981/6250)⟩, ⟨areaIndex (4,8,9),true,(139837/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmpStage0
