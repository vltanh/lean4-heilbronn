module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(633479/1000000)), ((21139/200000),(544877/1000000)), ((88479/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((30399/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((207193/500000),(907/1000)), ((134959/1000000),(788563/1000000)), ((39739/200000),(645551/1000000)), ((16981/62500),(834349/1000000)), ((71/100),(1)), ((119863/1000000),(279409/500000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(642587286039/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(191771453/200000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (642587286039/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (191771453/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 1 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 0 1 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,7,8)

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

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (0,5,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,2,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 3 1 4 8 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 3 4 7 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 4 3 5 7 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 7 0 1 3 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 3 7 1 4 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (4,7,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 3 1 2 4 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 3 1 4 7 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 9 1 3 4 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,4,8,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (3,7,8,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 14],⟨areaIndex (4,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 9],⟨areaIndex (1,7,8),false,(58891/200000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 31, 28],⟨areaIndex (3,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[5, 29, 13],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 29, 48, 37, 9],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 5,[39, 33, 38, 37, 7],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 32, 35, 33, 10],⟨areaIndex (1,5,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 7,[51, 17, 45, 33, 9],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 18, 34, 23, 10],⟨areaIndex (3,4,8),true,(226181/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 18, 33, 23, 7],⟨areaIndex (3,5,7),true,(117491/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 18, 45, 20, 9],⟨areaIndex (0,8,9),true,(121327/1000000)⟩⟩, .regular ⟨.polynomial 11,[40, 31, 37, 32, 8],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(19871/200000)⟩, ⟨areaIndex (0,8,9),true,(121327/1000000)⟩, ⟨areaIndex (3,5,7),true,(117491/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(226181/1000000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (1,5,8),true,(13143/125000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩,
   ⟨areaIndex (3,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,7,8),false,(58891/200000)⟩, ⟨areaIndex (4,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 21, 5, 26, 10],⟨areaIndex (3,5,8),true,(121327/1000000)⟩⟩, .regular ⟨.polynomial 13,[51, 21, 2, 24, 13],⟨areaIndex (0,7,9),true,(59/500)⟩⟩,
   .regular ⟨.polynomial 14,[4, 60, 33, 59, 36, 57, 15],⟨areaIndex (0,1,7),true,(25399/250000)⟩⟩, .regular ⟨.polynomial 15,[59, 23, 40, 50, 10, 27, 21],⟨areaIndex (1,7,8),true,(23657/250000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 57, 46],⟨areaIndex (0,1,3),true,(71899/250000)⟩⟩, .regular ⟨.polynomial 17,[57, 9, 8],⟨areaIndex (0,3,4),true,(16973/40000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 54, 5],⟨areaIndex (0,3,5),true,(307327/1000000)⟩⟩, .regular ⟨.polynomial 19,[60, 5, 32],⟨areaIndex (0,3,9),true,(38/125)⟩⟩,
   .regular ⟨.polynomial 20,[8, 46, 40],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 21,[51, 5, 35],⟨areaIndex (1,3,8),true,(70157/250000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (0,1,3),false,(23027/40000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (0,3,4),false,(178101/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(178101/250000)⟩, ⟨areaIndex (0,1,3),false,(23027/40000)⟩, ⟨areaIndex (1,3,8),true,(70157/250000)⟩,
   ⟨areaIndex (1,2,4),true,(57071/200000)⟩, ⟨areaIndex (0,3,9),true,(38/125)⟩, ⟨areaIndex (0,3,5),true,(307327/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(16973/40000)⟩, ⟨areaIndex (0,1,3),true,(71899/250000)⟩, ⟨areaIndex (1,7,8),true,(23657/250000)⟩,
   ⟨areaIndex (0,1,7),true,(25399/250000)⟩, ⟨areaIndex (0,7,9),true,(59/500)⟩, ⟨areaIndex (3,5,8),true,(121327/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[56],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .support 24 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [5, 2] ⟨areaIndex (1,3,9),true,(132929/1000000)⟩,
   .regular ⟨.polynomial 25,[20],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 26,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 58, 69, 13, 3, 4],⟨areaIndex (0,4,7),false,(265831/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 59, 70, 14, 73, 33],⟨areaIndex (1,4,7),false,(294141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[7, 60, 71, 15, 72, 3, 2],⟨areaIndex (2,5,7),false,(29129/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 61, 72, 16, 12, 62],⟨areaIndex (3,5,7),true,(161763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[39, 45, 18, 73, 78, 26, 65],⟨areaIndex (1,2,7),true,(47113/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[4, 45, 68, 25, 71, 19],⟨areaIndex (0,8,9),true,(36183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[5, 46, 69, 26, 80, 13, 1],⟨areaIndex (1,2,8),true,(126889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, false⟩,[39, 26, 61, 13, 9, 60],⟨areaIndex (1,8,9),true,(57899/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(57899/250000)⟩, ⟨areaIndex (1,2,8),true,(126889/1000000)⟩, ⟨areaIndex (0,8,9),true,(36183/250000)⟩,
   ⟨areaIndex (1,2,7),true,(47113/500000)⟩, ⟨areaIndex (3,5,7),true,(161763/1000000)⟩, ⟨areaIndex (2,5,7),false,(29129/50000)⟩,
   ⟨areaIndex (1,4,7),false,(294141/500000)⟩, ⟨areaIndex (0,4,7),false,(265831/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (1,3,9),true,(132929/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[40, 27, 62, 14, 38, 51],⟨areaIndex (4,8,9),false,(255503/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 49, 21, 63, 80, 76, 74],⟨areaIndex (0,5,8),true,(30601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[40, 48, 2, 64, 42, 12],⟨areaIndex (1,3,8),false,(254241/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 7, 58, 61, 85, 22, 82],⟨areaIndex (0,1,7),true,(152859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 49, 57, 58, 63, 8],⟨areaIndex (3,5,8),true,(136609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[4, 49, 52, 53, 79, 7],⟨areaIndex (0,7,9),true,(38161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[5, 50, 53, 54, 21, 7, 75],⟨areaIndex (1,2,7),true,(5367/40000)⟩⟩, .regular ⟨.polynomial 1,[27, 51],⟨areaIndex (1,4,9),true,(347239/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 85, 74],⟨areaIndex (0,1,3),true,(338859/1000000)⟩⟩, .regular ⟨.polynomial 28,[85, 7, 4],⟨areaIndex (0,3,5),true,(352013/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[87, 4, 59],⟨areaIndex (0,3,9),true,(84661/250000)⟩⟩, .regular ⟨.polynomial 30,[9, 82, 56],⟨areaIndex (0,5,7),true,(77101/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(77101/250000)⟩, ⟨areaIndex (0,3,9),true,(84661/250000)⟩, ⟨areaIndex (0,3,5),true,(352013/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(338859/1000000)⟩, ⟨areaIndex (1,4,9),true,(347239/500000)⟩, ⟨areaIndex (1,2,7),true,(5367/40000)⟩,
   ⟨areaIndex (0,7,9),true,(38161/250000)⟩, ⟨areaIndex (3,5,8),true,(136609/1000000)⟩, ⟨areaIndex (0,1,7),true,(152859/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(254241/500000)⟩, ⟨areaIndex (0,5,8),true,(30601/250000)⟩, ⟨areaIndex (4,8,9),false,(255503/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[13, 74, 68],⟨areaIndex (1,2,4),true,(312889/1000000)⟩⟩, .regular ⟨.polynomial 32,[41, 7, 87, 84, 20],⟨areaIndex (0,8,9),true,(4737/31250)⟩⟩,
   .regular ⟨.polynomial 4,[96, 6, 94, 83, 55],⟨areaIndex (0,1,9),true,(95911/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 81, 92, 82, 28],⟨areaIndex (3,5,7),true,(84491/500000)⟩⟩,
   .regular ⟨.polynomial 13,[90, 60, 2, 63, 15],⟨areaIndex (0,7,9),true,(153891/1000000)⟩⟩, .regular ⟨.polynomial 34,[79, 6, 63, 8, 9, 93, 29],⟨areaIndex (1,8,9),true,(10703/40000)⟩⟩,
   .regular ⟨.polynomial 35,[62, 36, 64, 95, 65, 94, 61],⟨areaIndex (4,7,8),true,(18817/200000)⟩⟩, .regular ⟨.polynomial 36,[3, 81, 64, 87, 69, 82, 25],⟨areaIndex (3,5,8),true,(30627/200000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 75, 10, 13, 99, 78, 59],⟨areaIndex (0,2,7),true,(30383/200000)⟩⟩, .regular ⟨.polynomial 38,[83, 70, 67, 87, 13, 71, 53],⟨areaIndex (3,4,7),true,(189893/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[102, 66, 14, 93, 7, 3, 64],⟨areaIndex (1,7,8),true,(94803/1000000)⟩⟩, .regular ⟨.polynomial 39,[2, 100, 81],⟨areaIndex (0,2,3),true,(67583/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(67583/200000)⟩, ⟨areaIndex (1,7,8),true,(94803/1000000)⟩, ⟨areaIndex (3,4,7),true,(189893/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(30383/200000)⟩, ⟨areaIndex (3,5,8),true,(30627/200000)⟩, ⟨areaIndex (4,7,8),true,(18817/200000)⟩,
   ⟨areaIndex (1,8,9),true,(10703/40000)⟩, ⟨areaIndex (0,7,9),true,(153891/1000000)⟩, ⟨areaIndex (3,5,7),true,(84491/500000)⟩,
   ⟨areaIndex (0,1,9),true,(95911/1000000)⟩, ⟨areaIndex (0,8,9),true,(4737/31250)⟩, ⟨areaIndex (1,2,4),true,(312889/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[100, 22, 4],⟨areaIndex (0,3,5),true,(368539/1000000)⟩⟩, .regular ⟨.polynomial 19,[102, 8, 74],⟨areaIndex (0,3,9),true,(339891/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[92, 3, 76],⟨areaIndex (1,3,8),true,(280803/1000000)⟩⟩, .regular ⟨.polynomial 40,[89, 4, 8],⟨areaIndex (1,4,7),true,(8809/31250)⟩⟩,
   .regular ⟨.polynomial 41,[9, 75, 72],⟨areaIndex (4,8,9),true,(56017/200000)⟩⟩, .regular ⟨.polynomial 22,[20],⟨areaIndex (0,3,4),false,(661141/1000000)⟩⟩,
   .support 24 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [4, 43] ⟨areaIndex (1,3,9),true,(148623/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[44, 97, 108, 27, 42, 1],⟨areaIndex (0,4,7),false,(248481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[45, 98, 109, 28, 7, 99],⟨areaIndex (3,5,7),true,(42913/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[3, 60, 61, 109, 3],⟨areaIndex (3,4,8),false,(462997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 15, 105, 62, 108, 17],⟨areaIndex (0,8,9),true,(2538/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 16, 106, 63, 117, 22, 28],⟨areaIndex (1,2,8),true,(7143/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(7143/50000)⟩, ⟨areaIndex (0,8,9),true,(2538/15625)⟩, ⟨areaIndex (3,4,8),false,(462997/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(42913/250000)⟩, ⟨areaIndex (0,4,7),false,(248481/500000)⟩, ⟨areaIndex (1,3,9),true,(148623/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(661141/1000000)⟩, ⟨areaIndex (4,8,9),true,(56017/200000)⟩, ⟨areaIndex (1,4,7),true,(8809/31250)⟩,
   ⟨areaIndex (1,3,8),true,(280803/1000000)⟩, ⟨areaIndex (0,3,9),true,(339891/1000000)⟩, ⟨areaIndex (0,3,5),true,(368539/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[76, 63, 98, 9, 74, 87],⟨areaIndex (4,8,9),false,(510831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[34, 87, 14, 103, 99, 3],⟨areaIndex (4,7,8),false,(138313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[44, 19, 15, 100, 117, 113, 26],⟨areaIndex (0,5,8),true,(31763/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[77, 10, 21, 101, 119, 113],⟨areaIndex (0,4,8),true,(13159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[78, 11, 22, 102, 80, 9],⟨areaIndex (1,3,8),false,(101153/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[79, 12, 23, 103, 79],⟨areaIndex (1,8,9),false,(26061/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[80, 13, 24, 104, 110, 93],⟨areaIndex (3,4,8),true,(227023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[51, 10, 98, 101, 125, 34, 122],⟨areaIndex (0,1,7),true,(42157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[7, 88, 91, 25, 118, 9],⟨areaIndex (0,7,9),true,(77959/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[8, 89, 92, 26, 32, 9, 114],⟨areaIndex (1,2,7),true,(142109/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 90],⟨areaIndex (1,4,9),true,(694653/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 124, 113],⟨areaIndex (0,1,3),true,(88657/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(88657/250000)⟩, ⟨areaIndex (1,4,9),true,(694653/1000000)⟩, ⟨areaIndex (1,2,7),true,(142109/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(77959/500000)⟩, ⟨areaIndex (0,1,7),true,(42157/250000)⟩, ⟨areaIndex (3,4,8),true,(227023/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(26061/50000)⟩, ⟨areaIndex (1,3,8),false,(101153/200000)⟩, ⟨areaIndex (0,4,8),true,(13159/125000)⟩,
   ⟨areaIndex (0,5,8),true,(31763/250000)⟩, ⟨areaIndex (4,7,8),false,(138313/500000)⟩, ⟨areaIndex (4,8,9),false,(510831/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 42,[124, 8, 5],⟨areaIndex (0,3,4),true,(85059/200000)⟩⟩, .regular ⟨.polynomial 42,[19, 125, 9],⟨areaIndex (3,4,8),false,(462869/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[126, 11, 30],⟨areaIndex (0,3,5),true,(373187/1000000)⟩⟩, .regular ⟨.polynomial 29,[128, 6, 100],⟨areaIndex (0,3,9),true,(170959/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 123, 97],⟨areaIndex (0,5,7),true,(78263/250000)⟩⟩, .regular ⟨.polynomial 31,[17, 115, 109],⟨areaIndex (1,2,4),true,(16443/50000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 9, 128, 125, 22],⟨areaIndex (0,8,9),true,(162901/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 121, 132, 122, 68],⟨areaIndex (3,5,7),true,(172403/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[136, 108, 131, 124, 26],⟨areaIndex (1,4,5),true,(112489/1000000)⟩⟩, .regular ⟨.polynomial 44,[35, 101, 107, 104, 19],⟨areaIndex (3,7,9),true,(47553/500000)⟩⟩,
   .regular ⟨.polynomial 13,[132, 102, 3, 105, 21],⟨areaIndex (0,7,9),true,(39001/250000)⟩⟩, .regular ⟨.polynomial 45,[5, 135, 115, 11, 121, 35, 29],⟨areaIndex (1,2,8),true,(35919/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(35919/250000)⟩, ⟨areaIndex (0,7,9),true,(39001/250000)⟩, ⟨areaIndex (3,7,9),true,(47553/500000)⟩,
   ⟨areaIndex (1,4,5),true,(112489/1000000)⟩, ⟨areaIndex (3,5,7),true,(172403/1000000)⟩, ⟨areaIndex (0,8,9),true,(162901/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(16443/50000)⟩, ⟨areaIndex (0,5,7),true,(78263/250000)⟩, ⟨areaIndex (0,3,9),true,(170959/500000)⟩,
   ⟨areaIndex (0,3,5),true,(373187/1000000)⟩, ⟨areaIndex (3,4,8),false,(462869/1000000)⟩, ⟨areaIndex (0,3,4),true,(85059/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 46,[32, 136, 41, 12, 122, 137, 30],⟨areaIndex (1,7,8),true,(129/1250)⟩⟩, .regular ⟨.polynomial 34,[123, 9, 32, 13, 14, 137, 31],⟨areaIndex (1,8,9),true,(74011/250000)⟩⟩,
   .regular ⟨.polynomial 35,[106, 13, 33, 139, 109, 138, 105],⟨areaIndex (4,7,8),true,(11791/125000)⟩⟩, .regular ⟨.polynomial 36,[7, 125, 108, 131, 113, 6, 69],⟨areaIndex (3,5,8),true,(619/4000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 119, 13, 18, 143, 122, 103],⟨areaIndex (0,2,7),true,(162217/1000000)⟩⟩, .regular ⟨.polynomial 38,[127, 7, 36, 131, 18, 115, 23],⟨areaIndex (3,4,7),true,(190889/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[134, 110, 128, 8, 39, 113, 16],⟨areaIndex (1,7,9),true,(107483/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 144, 125],⟨areaIndex (0,2,3),true,(348217/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[144, 29, 4],⟨areaIndex (0,3,5),true,(187401/500000)⟩⟩, .regular ⟨.polynomial 19,[146, 10, 11],⟨areaIndex (0,3,9),true,(34411/100000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 132, 126],⟨areaIndex (1,2,4),true,(82419/250000)⟩⟩, .regular ⟨.polynomial 21,[137, 10, 121],⟨areaIndex (1,3,8),true,(723/2500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(723/2500)⟩, ⟨areaIndex (1,2,4),true,(82419/250000)⟩, ⟨areaIndex (0,3,9),true,(34411/100000)⟩,
   ⟨areaIndex (0,3,5),true,(187401/500000)⟩, ⟨areaIndex (0,2,3),true,(348217/1000000)⟩, ⟨areaIndex (1,7,9),true,(107483/500000)⟩,
   ⟨areaIndex (3,4,7),true,(190889/1000000)⟩, ⟨areaIndex (0,2,7),true,(162217/1000000)⟩, ⟨areaIndex (3,5,8),true,(619/4000)⟩,
   ⟨areaIndex (4,7,8),true,(11791/125000)⟩, ⟨areaIndex (1,8,9),true,(74011/250000)⟩, ⟨areaIndex (1,7,8),true,(129/1250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[134, 11, 9],⟨areaIndex (1,4,7),true,(9079/31250)⟩⟩, .regular ⟨.polynomial 48,[111, 6, 120],⟨areaIndex (1,4,7),false,(586339/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 121, 118],⟨areaIndex (4,8,9),true,(35041/125000)⟩⟩, .regular ⟨.polynomial 22,[26],⟨areaIndex (0,1,3),false,(114941/200000)⟩⟩,
   .regular ⟨.polynomial 22,[28],⟨areaIndex (0,3,4),false,(161343/250000)⟩⟩, .support 24 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [7, 1] ⟨areaIndex (1,3,9),true,(75397/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 144, 155, 34, 89, 1],⟨areaIndex (0,4,7),false,(486019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 145, 156, 35, 10, 146],⟨areaIndex (3,5,7),true,(34591/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[3, 37, 40, 156, 3],⟨areaIndex (3,4,8),false,(4471/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 18, 152, 41, 155, 22],⟨areaIndex (0,8,9),true,(166587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 19, 153, 42, 164, 11, 36],⟨areaIndex (1,2,8),true,(5957/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[123, 40, 145, 11, 121, 134],⟨areaIndex (4,8,9),false,(251217/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(251217/500000)⟩, ⟨areaIndex (1,2,8),true,(5957/40000)⟩, ⟨areaIndex (0,8,9),true,(166587/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(4471/10000)⟩, ⟨areaIndex (3,5,7),true,(34591/200000)⟩, ⟨areaIndex (0,4,7),false,(486019/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(75397/500000)⟩, ⟨areaIndex (0,3,4),false,(161343/250000)⟩, ⟨areaIndex (0,1,3),false,(114941/200000)⟩,
   ⟨areaIndex (4,8,9),true,(35041/125000)⟩, ⟨areaIndex (1,4,7),false,(586339/1000000)⟩, ⟨areaIndex (1,4,7),true,(9079/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[43, 134, 23, 150, 146, 3],⟨areaIndex (4,7,8),false,(132787/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[11, 22, 24, 147, 164, 160, 32],⟨areaIndex (0,5,8),true,(63951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[124, 11, 24, 148, 166, 160],⟨areaIndex (0,4,8),true,(105301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[125, 12, 25, 149, 127, 9],⟨areaIndex (1,3,8),false,(31581/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[126, 13, 26, 150, 126],⟨areaIndex (1,8,9),false,(520977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[127, 14, 27, 151, 157, 140],⟨areaIndex (3,4,8),true,(227211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[98, 10, 145, 148, 172, 42, 169],⟨areaIndex (0,1,7),true,(86739/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[7, 135, 138, 28, 165, 9],⟨areaIndex (0,7,9),true,(159293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[8, 136, 139, 29, 21, 9, 161],⟨areaIndex (1,2,7),true,(3679/25000)⟩⟩, .regular ⟨.polynomial 0,[143, 30],⟨areaIndex (1,3,4),true,(347089/500000)⟩⟩,
   .regular ⟨.polynomial 1,[33, 138],⟨areaIndex (1,4,9),true,(14061/20000)⟩⟩, .regular ⟨.polynomial 27,[4, 172, 161],⟨areaIndex (0,1,3),true,(179739/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(179739/500000)⟩, ⟨areaIndex (1,4,9),true,(14061/20000)⟩, ⟨areaIndex (1,3,4),true,(347089/500000)⟩,
   ⟨areaIndex (1,2,7),true,(3679/25000)⟩, ⟨areaIndex (0,7,9),true,(159293/1000000)⟩, ⟨areaIndex (0,1,7),true,(86739/500000)⟩,
   ⟨areaIndex (3,4,8),true,(227211/1000000)⟩, ⟨areaIndex (1,8,9),false,(520977/1000000)⟩, ⟨areaIndex (1,3,8),false,(31581/62500)⟩,
   ⟨areaIndex (0,4,8),true,(105301/1000000)⟩, ⟨areaIndex (0,5,8),true,(63951/500000)⟩, ⟨areaIndex (4,7,8),false,(132787/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[172, 9, 6],⟨areaIndex (0,3,4),true,(53189/125000)⟩⟩, .regular ⟨.polynomial 42,[20, 173, 10],⟨areaIndex (3,4,8),false,(447071/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[174, 12, 34],⟨areaIndex (0,3,5),true,(93913/250000)⟩⟩, .regular ⟨.polynomial 29,[176, 7, 41],⟨areaIndex (0,3,9),true,(347399/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 171, 145],⟨areaIndex (0,5,7),true,(156951/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 163, 157],⟨areaIndex (1,2,4),true,(13397/40000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 10, 176, 173, 23],⟨areaIndex (0,8,9),true,(167309/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 46, 182, 9, 142],⟨areaIndex (0,1,4),true,(53019/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 170, 181, 171, 28],⟨areaIndex (3,5,7),true,(173093/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 157, 180, 11, 28],⟨areaIndex (1,4,5),true,(115313/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 31, 180, 168, 144],⟨areaIndex (0,4,8),true,(1647/15625)⟩⟩, .regular ⟨.polynomial 8,[13, 32, 169, 158, 145],⟨areaIndex (3,4,8),true,(227267/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(227267/1000000)⟩, ⟨areaIndex (0,4,8),true,(1647/15625)⟩, ⟨areaIndex (1,4,5),true,(115313/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(173093/1000000)⟩, ⟨areaIndex (0,1,4),true,(53019/500000)⟩, ⟨areaIndex (0,8,9),true,(167309/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(13397/40000)⟩, ⟨areaIndex (0,5,7),true,(156951/500000)⟩, ⟨areaIndex (0,3,9),true,(347399/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(93913/250000)⟩, ⟨areaIndex (3,4,8),false,(447071/1000000)⟩, ⟨areaIndex (0,3,4),true,(53189/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[42, 152, 158, 155, 23],⟨areaIndex (3,7,9),true,(99413/1000000)⟩⟩, .regular ⟨.polynomial 13,[183, 153, 6, 156, 25],⟨areaIndex (0,7,9),true,(159427/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 186, 166, 14, 172, 42, 33],⟨areaIndex (1,2,8),true,(37561/250000)⟩⟩, .regular ⟨.polynomial 46,[38, 187, 48, 15, 173, 188, 34],⟨areaIndex (1,7,8),true,(107809/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[174, 12, 37, 16, 17, 188, 35],⟨areaIndex (1,8,9),true,(307517/1000000)⟩⟩, .regular ⟨.polynomial 35,[157, 16, 38, 190, 160, 189, 156],⟨areaIndex (4,7,8),true,(47191/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 176, 159, 20, 164, 8, 40],⟨areaIndex (3,5,8),true,(19481/125000)⟩⟩, .regular ⟨.polynomial 37,[19, 170, 16, 22, 194, 173, 154],⟨areaIndex (0,2,7),true,(82927/500000)⟩⟩,
   .regular ⟨.polynomial 38,[178, 7, 41, 182, 21, 166, 27],⟨areaIndex (3,4,7),true,(193289/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 161, 179, 8, 45, 164, 19],⟨areaIndex (1,7,9),true,(112621/500000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 195, 176],⟨areaIndex (0,2,3),true,(175927/500000)⟩⟩, .regular ⟨.polynomial 17,[195, 12, 11],⟨areaIndex (0,3,4),true,(17027/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(17027/40000)⟩, ⟨areaIndex (0,2,3),true,(175927/500000)⟩, ⟨areaIndex (1,7,9),true,(112621/500000)⟩,
   ⟨areaIndex (3,4,7),true,(193289/1000000)⟩, ⟨areaIndex (0,2,7),true,(82927/500000)⟩, ⟨areaIndex (3,5,8),true,(19481/125000)⟩,
   ⟨areaIndex (4,7,8),true,(47191/500000)⟩, ⟨areaIndex (1,8,9),true,(307517/1000000)⟩, ⟨areaIndex (1,7,8),true,(107809/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(37561/250000)⟩, ⟨areaIndex (0,7,9),true,(159427/1000000)⟩, ⟨areaIndex (3,7,9),true,(99413/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[196, 34, 5],⟨areaIndex (0,3,5),true,(1507/4000)⟩⟩, .regular ⟨.polynomial 19,[198, 11, 12],⟨areaIndex (0,3,9),true,(2199/6250)⟩⟩,
   .regular ⟨.polynomial 20,[11, 184, 178],⟨areaIndex (1,2,4),true,(84061/250000)⟩⟩, .regular ⟨.polynomial 21,[189, 11, 173],⟨areaIndex (1,3,8),true,(293809/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[186, 12, 10],⟨areaIndex (1,4,7),true,(295191/1000000)⟩⟩, .regular ⟨.polynomial 48,[163, 7, 172],⟨areaIndex (1,4,7),false,(576063/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[188, 164, 13],⟨areaIndex (4,8,9),false,(123447/250000)⟩⟩, .regular ⟨.polynomial 41,[13, 174, 171],⟨areaIndex (4,8,9),true,(140191/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8],⟨areaIndex (0,1,3),false,(22973/40000)⟩⟩, .regular ⟨.polynomial 22,[33],⟨areaIndex (0,3,4),false,(320261/500000)⟩⟩,
   .regular ⟨.polynomial 23,[36],⟨areaIndex (0,1,4),false,(152911/500000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (1,3,4),false,(446981/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(446981/500000)⟩, ⟨areaIndex (0,1,4),false,(152911/500000)⟩, ⟨areaIndex (0,3,4),false,(320261/500000)⟩,
   ⟨areaIndex (0,1,3),false,(22973/40000)⟩, ⟨areaIndex (4,8,9),true,(140191/500000)⟩, ⟨areaIndex (4,8,9),false,(123447/250000)⟩,
   ⟨areaIndex (1,4,7),false,(576063/1000000)⟩, ⟨areaIndex (1,4,7),true,(295191/1000000)⟩, ⟨areaIndex (1,3,8),true,(293809/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(84061/250000)⟩, ⟨areaIndex (0,3,9),true,(2199/6250)⟩, ⟨areaIndex (0,3,5),true,(1507/4000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 24 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [10, 3] ⟨areaIndex (1,3,9),true,(19289/125000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 199, 210, 42, 2, 3],⟨areaIndex (0,4,7),false,(241303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 200, 211, 43, 13, 201],⟨areaIndex (3,5,7),true,(34677/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 27, 28, 211, 5],⟨areaIndex (3,4,8),false,(221057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 22, 207, 29, 210, 26],⟨areaIndex (0,8,9),true,(168557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 23, 208, 30, 219, 14, 44],⟨areaIndex (1,2,8),true,(151703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[50, 188, 26, 204, 200, 2],⟨areaIndex (4,7,8),false,(52451/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[13, 25, 27, 201, 218, 214, 38],⟨areaIndex (0,5,8),true,(64331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[178, 12, 27, 202, 36, 214],⟨areaIndex (0,4,8),true,(52707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[179, 13, 28, 203, 9, 8],⟨areaIndex (1,3,8),false,(504677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[180, 14, 29, 204, 180],⟨areaIndex (1,8,9),false,(520923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[181, 15, 30, 205, 49, 194],⟨areaIndex (3,4,8),true,(227309/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(227309/1000000)⟩, ⟨areaIndex (1,8,9),false,(520923/1000000)⟩, ⟨areaIndex (1,3,8),false,(504677/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(52707/500000)⟩, ⟨areaIndex (0,5,8),true,(64331/500000)⟩, ⟨areaIndex (4,7,8),false,(52451/200000)⟩,
   ⟨areaIndex (1,2,8),true,(151703/1000000)⟩, ⟨areaIndex (0,8,9),true,(168557/1000000)⟩, ⟨areaIndex (3,4,8),false,(221057/500000)⟩,
   ⟨areaIndex (3,5,7),true,(34677/200000)⟩, ⟨areaIndex (0,4,7),false,(241303/500000)⟩, ⟨areaIndex (1,3,9),true,(19289/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[152, 9, 199, 202, 226, 48, 223],⟨areaIndex (0,1,7),true,(17497/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[18, 189, 192, 31, 219, 8],⟨areaIndex (0,7,9),true,(162453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[19, 190, 193, 32, 23, 8, 215],⟨areaIndex (1,2,7),true,(37467/250000)⟩⟩, .regular ⟨.polynomial 0,[197, 33],⟨areaIndex (1,3,4),true,(86779/125000)⟩⟩,
   .regular ⟨.polynomial 1,[36, 192],⟨areaIndex (1,4,9),true,(707659/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 226, 215],⟨areaIndex (0,1,3),true,(36097/100000)⟩⟩,
   .regular ⟨.polynomial 42,[226, 9, 6],⟨areaIndex (0,3,4),true,(425723/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 227, 10],⟨areaIndex (3,4,8),false,(110527/250000)⟩⟩,
   .regular ⟨.polynomial 28,[228, 12, 37],⟨areaIndex (0,3,5),true,(37751/100000)⟩⟩, .regular ⟨.polynomial 29,[230, 7, 44],⟨areaIndex (0,3,9),true,(177433/500000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 225, 199],⟨areaIndex (0,5,7),true,(157331/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 217, 211],⟨areaIndex (1,2,4),true,(337703/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(337703/1000000)⟩, ⟨areaIndex (0,5,7),true,(157331/500000)⟩, ⟨areaIndex (0,3,9),true,(177433/500000)⟩,
   ⟨areaIndex (0,3,5),true,(37751/100000)⟩, ⟨areaIndex (3,4,8),false,(110527/250000)⟩, ⟨areaIndex (0,3,4),true,(425723/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(36097/100000)⟩, ⟨areaIndex (1,4,9),true,(707659/1000000)⟩, ⟨areaIndex (1,3,4),true,(86779/125000)⟩,
   ⟨areaIndex (1,2,7),true,(37467/250000)⟩, ⟨areaIndex (0,7,9),true,(162453/1000000)⟩, ⟨areaIndex (0,1,7),true,(17497/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[15, 10, 230, 227, 22],⟨areaIndex (0,8,9),true,(8461/50000)⟩⟩, .regular ⟨.polynomial 49,[7, 51, 236, 9, 196],⟨areaIndex (0,1,4),true,(53621/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 224, 235, 225, 29],⟨areaIndex (3,5,7),true,(43377/250000)⟩⟩, .regular ⟨.polynomial 43,[1, 211, 234, 11, 29],⟨areaIndex (1,4,5),true,(116369/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 32, 234, 222, 198],⟨areaIndex (0,4,8),true,(1653/15625)⟩⟩, .regular ⟨.polynomial 8,[13, 33, 223, 212, 199],⟨areaIndex (3,4,8),true,(113663/500000)⟩⟩,
   .regular ⟨.polynomial 44,[45, 206, 212, 209, 23],⟨areaIndex (3,7,9),true,(50761/500000)⟩⟩, .regular ⟨.polynomial 13,[237, 207, 6, 210, 36],⟨areaIndex (0,7,9),true,(81289/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 240, 220, 14, 226, 45, 34],⟨areaIndex (1,2,8),true,(15253/100000)⟩⟩, .regular ⟨.polynomial 46,[40, 241, 51, 15, 227, 242, 35],⟨areaIndex (1,7,8),true,(6847/62500)⟩⟩,
   .regular ⟨.polynomial 34,[228, 12, 38, 16, 17, 242, 36],⟨areaIndex (1,8,9),true,(312283/1000000)⟩⟩, .regular ⟨.polynomial 35,[211, 16, 39, 244, 214, 243, 210],⟨areaIndex (4,7,8),true,(47207/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(47207/500000)⟩, ⟨areaIndex (1,8,9),true,(312283/1000000)⟩, ⟨areaIndex (1,7,8),true,(6847/62500)⟩,
   ⟨areaIndex (1,2,8),true,(15253/100000)⟩, ⟨areaIndex (0,7,9),true,(81289/500000)⟩, ⟨areaIndex (3,7,9),true,(50761/500000)⟩,
   ⟨areaIndex (3,4,8),true,(113663/500000)⟩, ⟨areaIndex (0,4,8),true,(1653/15625)⟩, ⟨areaIndex (1,4,5),true,(116369/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(43377/250000)⟩, ⟨areaIndex (0,1,4),true,(53621/500000)⟩, ⟨areaIndex (0,8,9),true,(8461/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[9, 230, 213, 20, 218, 8, 42],⟨areaIndex (3,5,8),true,(1271/8000)⟩⟩, .regular ⟨.polynomial 37,[19, 224, 16, 22, 248, 227, 208],⟨areaIndex (0,2,7),true,(167583/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[232, 7, 42, 236, 21, 220, 27],⟨areaIndex (3,4,7),true,(97259/500000)⟩⟩, .regular ⟨.polynomial 47,[23, 215, 233, 8, 47, 218, 19],⟨areaIndex (1,7,9),true,(45839/200000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 249, 230],⟨areaIndex (0,2,3),true,(353583/1000000)⟩⟩, .regular ⟨.polynomial 17,[249, 12, 11],⟨areaIndex (0,3,4),true,(213059/500000)⟩⟩,
   .regular ⟨.polynomial 18,[250, 34, 5],⟨areaIndex (0,3,5),true,(380537/1000000)⟩⟩, .regular ⟨.polynomial 19,[252, 11, 12],⟨areaIndex (0,3,9),true,(3571/10000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 238, 232],⟨areaIndex (1,2,4),true,(33853/100000)⟩⟩, .regular ⟨.polynomial 21,[243, 11, 227],⟨areaIndex (1,3,8),true,(4618/15625)⟩⟩,
   .regular ⟨.polynomial 40,[240, 12, 10],⟨areaIndex (1,4,7),true,(148483/500000)⟩⟩, .regular ⟨.polynomial 48,[217, 7, 226],⟨areaIndex (1,4,7),false,(57211/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(57211/100000)⟩, ⟨areaIndex (1,4,7),true,(148483/500000)⟩, ⟨areaIndex (1,3,8),true,(4618/15625)⟩,
   ⟨areaIndex (1,2,4),true,(33853/100000)⟩, ⟨areaIndex (0,3,9),true,(3571/10000)⟩, ⟨areaIndex (0,3,5),true,(380537/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(213059/500000)⟩, ⟨areaIndex (0,2,3),true,(353583/1000000)⟩, ⟨areaIndex (1,7,9),true,(45839/200000)⟩,
   ⟨areaIndex (3,4,7),true,(97259/500000)⟩, ⟨areaIndex (0,2,7),true,(167583/1000000)⟩, ⟨areaIndex (3,5,8),true,(1271/8000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 50,[242, 218, 13],⟨areaIndex (4,8,9),false,(244511/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 228, 225],⟨areaIndex (4,8,9),true,(140207/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8],⟨areaIndex (0,1,3),false,(286941/500000)⟩⟩, .regular ⟨.polynomial 22,[33],⟨areaIndex (0,3,4),false,(63903/100000)⟩⟩,
   .regular ⟨.polynomial 23,[36],⟨areaIndex (0,1,4),false,(38221/125000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (1,3,4),false,(446379/500000)⟩⟩,
   .support 24 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [10, 3] ⟨areaIndex (1,3,9),true,(78387/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 253, 264, 42, 2, 3],⟨areaIndex (0,4,7),false,(240733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 254, 265, 43, 13, 255],⟨areaIndex (3,5,7),true,(174133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 27, 28, 265, 5],⟨areaIndex (3,4,8),false,(220119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 22, 261, 29, 264, 26],⟨areaIndex (0,8,9),true,(10611/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 23, 262, 30, 273, 14, 44],⟨areaIndex (1,2,8),true,(76461/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(76461/500000)⟩, ⟨areaIndex (0,8,9),true,(10611/62500)⟩, ⟨areaIndex (3,4,8),false,(220119/500000)⟩,
   ⟨areaIndex (3,5,7),true,(174133/1000000)⟩, ⟨areaIndex (0,4,7),false,(240733/500000)⟩, ⟨areaIndex (1,3,9),true,(78387/500000)⟩,
   ⟨areaIndex (1,3,4),false,(446379/500000)⟩, ⟨areaIndex (0,1,4),false,(38221/125000)⟩, ⟨areaIndex (0,3,4),false,(63903/100000)⟩,
   ⟨areaIndex (0,1,3),false,(286941/500000)⟩, ⟨areaIndex (4,8,9),true,(140207/500000)⟩, ⟨areaIndex (4,8,9),false,(244511/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[50, 242, 26, 258, 254, 2],⟨areaIndex (4,7,8),false,(5217/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[13, 25, 27, 255, 272, 268, 38],⟨areaIndex (0,5,8),true,(16129/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[232, 12, 27, 256, 36, 268],⟨areaIndex (0,4,8),true,(26449/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[233, 13, 28, 257, 9, 8],⟨areaIndex (1,3,8),false,(503687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[234, 14, 29, 258, 234],⟨areaIndex (1,8,9),false,(520891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[235, 15, 30, 259, 49, 248],⟨areaIndex (3,4,8),true,(227351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[206, 9, 253, 256, 280, 48, 277],⟨areaIndex (0,1,7),true,(175429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[18, 243, 246, 31, 273, 8],⟨areaIndex (0,7,9),true,(164269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[19, 244, 247, 32, 23, 8, 269],⟨areaIndex (1,2,7),true,(151089/1000000)⟩⟩, .regular ⟨.polynomial 0,[251, 33],⟨areaIndex (1,3,4),true,(86783/125000)⟩⟩,
   .regular ⟨.polynomial 1,[36, 246],⟨areaIndex (1,4,9),true,(354701/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 280, 269],⟨areaIndex (0,1,3),true,(361429/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(361429/1000000)⟩, ⟨areaIndex (1,4,9),true,(354701/500000)⟩, ⟨areaIndex (1,3,4),true,(86783/125000)⟩,
   ⟨areaIndex (1,2,7),true,(151089/1000000)⟩, ⟨areaIndex (0,7,9),true,(164269/1000000)⟩, ⟨areaIndex (0,1,7),true,(175429/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(227351/1000000)⟩, ⟨areaIndex (1,8,9),false,(520891/1000000)⟩, ⟨areaIndex (1,3,8),false,(503687/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(26449/250000)⟩, ⟨areaIndex (0,5,8),true,(16129/125000)⟩, ⟨areaIndex (4,7,8),false,(5217/20000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[280, 9, 6],⟨areaIndex (0,3,4),true,(426147/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 281, 10],⟨areaIndex (3,4,8),false,(220117/500000)⟩⟩,
   .regular ⟨.polynomial 28,[282, 12, 37],⟨areaIndex (0,3,5),true,(380907/1000000)⟩⟩, .regular ⟨.polynomial 29,[284, 7, 44],⟨areaIndex (0,3,9),true,(358791/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 279, 253],⟨areaIndex (0,5,7),true,(39379/125000)⟩⟩, .regular ⟨.polynomial 31,[17, 271, 265],⟨areaIndex (1,2,4),true,(169461/500000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 10, 284, 281, 22],⟨areaIndex (0,8,9),true,(170149/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 51, 290, 9, 250],⟨areaIndex (0,1,4),true,(26921/250000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 278, 289, 279, 29],⟨areaIndex (3,5,7),true,(174193/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 265, 288, 11, 29],⟨areaIndex (1,4,5),true,(116709/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 32, 288, 276, 252],⟨areaIndex (0,4,8),true,(52967/500000)⟩⟩, .regular ⟨.polynomial 8,[13, 33, 277, 266, 253],⟨areaIndex (3,4,8),true,(227361/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(227361/1000000)⟩, ⟨areaIndex (0,4,8),true,(52967/500000)⟩, ⟨areaIndex (1,4,5),true,(116709/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(174193/1000000)⟩, ⟨areaIndex (0,1,4),true,(26921/250000)⟩, ⟨areaIndex (0,8,9),true,(170149/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(169461/500000)⟩, ⟨areaIndex (0,5,7),true,(39379/125000)⟩, ⟨areaIndex (0,3,9),true,(358791/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(380907/1000000)⟩, ⟨areaIndex (3,4,8),false,(220117/500000)⟩, ⟨areaIndex (0,3,4),true,(426147/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[45, 260, 266, 263, 23],⟨areaIndex (3,7,9),true,(102507/1000000)⟩⟩, .regular ⟨.polynomial 13,[291, 261, 6, 264, 36],⟨areaIndex (0,7,9),true,(164339/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 294, 274, 14, 280, 45, 34],⟨areaIndex (1,2,8),true,(76691/500000)⟩⟩, .regular ⟨.polynomial 46,[40, 295, 51, 15, 281, 296, 35],⟨areaIndex (1,7,8),true,(13769/125000)⟩⟩,
   .regular ⟨.polynomial 34,[282, 12, 38, 16, 17, 296, 36],⟨areaIndex (1,8,9),true,(39257/125000)⟩⟩, .regular ⟨.polynomial 35,[265, 16, 39, 298, 268, 297, 264],⟨areaIndex (4,7,8),true,(94467/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 284, 267, 20, 272, 8, 42],⟨areaIndex (3,5,8),true,(10009/62500)⟩⟩, .regular ⟨.polynomial 37,[19, 278, 16, 22, 302, 281, 262],⟨areaIndex (0,2,7),true,(21087/125000)⟩⟩,
   .regular ⟨.polynomial 38,[286, 7, 42, 290, 21, 274, 27],⟨areaIndex (3,4,7),true,(195023/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 269, 287, 8, 47, 272, 19],⟨areaIndex (1,7,9),true,(115377/500000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 303, 284],⟨areaIndex (0,2,3),true,(44337/125000)⟩⟩, .regular ⟨.polynomial 17,[303, 12, 11],⟨areaIndex (0,3,4),true,(85259/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(85259/200000)⟩, ⟨areaIndex (0,2,3),true,(44337/125000)⟩, ⟨areaIndex (1,7,9),true,(115377/500000)⟩,
   ⟨areaIndex (3,4,7),true,(195023/1000000)⟩, ⟨areaIndex (0,2,7),true,(21087/125000)⟩, ⟨areaIndex (3,5,8),true,(10009/62500)⟩,
   ⟨areaIndex (4,7,8),true,(94467/1000000)⟩, ⟨areaIndex (1,8,9),true,(39257/125000)⟩, ⟨areaIndex (1,7,8),true,(13769/125000)⟩,
   ⟨areaIndex (1,2,8),true,(76691/500000)⟩, ⟨areaIndex (0,7,9),true,(164339/1000000)⟩, ⟨areaIndex (3,7,9),true,(102507/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 18,[304, 34, 5],⟨areaIndex (0,3,5),true,(11943/31250)⟩⟩, .regular ⟨.polynomial 19,[306, 11, 12],⟨areaIndex (0,3,9),true,(179923/500000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 292, 286],⟨areaIndex (1,2,4),true,(169691/500000)⟩⟩, .regular ⟨.polynomial 21,[297, 11, 281],⟨areaIndex (1,3,8),true,(37019/125000)⟩⟩,
   .regular ⟨.polynomial 40,[294, 12, 10],⟨areaIndex (1,4,7),true,(297619/1000000)⟩⟩, .regular ⟨.polynomial 48,[271, 7, 280],⟨areaIndex (1,4,7),false,(570551/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[296, 272, 13],⟨areaIndex (4,8,9),false,(487249/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 282, 279],⟨areaIndex (4,8,9),true,(280467/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8],⟨areaIndex (0,1,3),false,(114741/200000)⟩⟩, .regular ⟨.polynomial 22,[33],⟨areaIndex (0,3,4),false,(638571/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[36],⟨areaIndex (0,1,4),false,(38217/125000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (1,3,4),false,(223079/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(223079/250000)⟩, ⟨areaIndex (0,1,4),false,(38217/125000)⟩, ⟨areaIndex (0,3,4),false,(638571/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(114741/200000)⟩, ⟨areaIndex (4,8,9),true,(280467/1000000)⟩, ⟨areaIndex (4,8,9),false,(487249/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(570551/1000000)⟩, ⟨areaIndex (1,4,7),true,(297619/1000000)⟩, ⟨areaIndex (1,3,8),true,(37019/125000)⟩,
   ⟨areaIndex (1,2,4),true,(169691/500000)⟩, ⟨areaIndex (0,3,9),true,(179923/500000)⟩, ⟨areaIndex (0,3,5),true,(11943/31250)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 24 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [10, 3] ⟨areaIndex (1,3,9),true,(79021/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 307, 318, 42, 2, 3],⟨areaIndex (0,4,7),false,(240551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 308, 319, 43, 13, 309],⟨areaIndex (3,5,7),true,(43613/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 27, 28, 319, 5],⟨areaIndex (3,4,8),false,(439637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 22, 315, 29, 318, 26],⟨areaIndex (0,8,9),true,(8517/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 23, 316, 30, 327, 14, 44],⟨areaIndex (1,2,8),true,(153417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[50, 296, 26, 312, 308, 2],⟨areaIndex (4,7,8),false,(130059/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[13, 25, 27, 309, 326, 322, 38],⟨areaIndex (0,5,8),true,(129191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[286, 12, 27, 310, 36, 322],⟨areaIndex (0,4,8),true,(105941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[287, 13, 28, 311, 9, 8],⟨areaIndex (1,3,8),false,(100649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[288, 14, 29, 312, 288],⟨areaIndex (1,8,9),false,(260419/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[289, 15, 30, 313, 49, 302],⟨areaIndex (3,4,8),true,(113701/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(113701/500000)⟩, ⟨areaIndex (1,8,9),false,(260419/500000)⟩, ⟨areaIndex (1,3,8),false,(100649/200000)⟩,
   ⟨areaIndex (0,4,8),true,(105941/1000000)⟩, ⟨areaIndex (0,5,8),true,(129191/1000000)⟩, ⟨areaIndex (4,7,8),false,(130059/500000)⟩,
   ⟨areaIndex (1,2,8),true,(153417/1000000)⟩, ⟨areaIndex (0,8,9),true,(8517/50000)⟩, ⟨areaIndex (3,4,8),false,(439637/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(43613/250000)⟩, ⟨areaIndex (0,4,7),false,(240551/500000)⟩, ⟨areaIndex (1,3,9),true,(79021/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[260, 9, 307, 310, 334, 48, 331],⟨areaIndex (0,1,7),true,(17557/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[18, 297, 300, 31, 327, 8],⟨areaIndex (0,7,9),true,(82487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[19, 298, 301, 32, 23, 8, 323],⟨areaIndex (1,2,7),true,(151557/1000000)⟩⟩, .regular ⟨.polynomial 0,[305, 33],⟨areaIndex (1,3,4),true,(694317/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[36, 300],⟨areaIndex (1,4,9),true,(355001/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 334, 323],⟨areaIndex (0,1,3),true,(36157/100000)⟩⟩,
   .regular ⟨.polynomial 42,[334, 9, 6],⟨areaIndex (0,3,4),true,(426343/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 335, 10],⟨areaIndex (3,4,8),false,(43963/100000)⟩⟩,
   .regular ⟨.polynomial 28,[336, 12, 37],⟨areaIndex (0,3,5),true,(76467/200000)⟩⟩, .regular ⟨.polynomial 29,[338, 7, 44],⟨areaIndex (0,3,9),true,(360481/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 333, 307],⟨areaIndex (0,5,7),true,(315191/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 325, 319],⟨areaIndex (1,2,4),true,(339417/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(339417/1000000)⟩, ⟨areaIndex (0,5,7),true,(315191/1000000)⟩, ⟨areaIndex (0,3,9),true,(360481/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(76467/200000)⟩, ⟨areaIndex (3,4,8),false,(43963/100000)⟩, ⟨areaIndex (0,3,4),true,(426343/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(36157/100000)⟩, ⟨areaIndex (1,4,9),true,(355001/500000)⟩, ⟨areaIndex (1,3,4),true,(694317/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(151557/1000000)⟩, ⟨areaIndex (0,7,9),true,(82487/500000)⟩, ⟨areaIndex (0,1,7),true,(17557/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[15, 10, 338, 335, 22],⟨areaIndex (0,8,9),true,(85241/500000)⟩⟩, .regular ⟨.polynomial 49,[7, 51, 344, 9, 304],⟨areaIndex (0,1,4),true,(107829/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 332, 343, 333, 29],⟨areaIndex (3,5,7),true,(87239/500000)⟩⟩, .regular ⟨.polynomial 43,[1, 319, 342, 11, 29],⟨areaIndex (1,4,5),true,(58411/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 32, 342, 330, 306],⟨areaIndex (0,4,8),true,(52993/500000)⟩⟩, .regular ⟨.polynomial 8,[13, 33, 331, 320, 307],⟨areaIndex (3,4,8),true,(227419/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[45, 314, 320, 317, 23],⟨areaIndex (3,7,9),true,(1609/15625)⟩⟩, .regular ⟨.polynomial 13,[345, 315, 6, 318, 36],⟨areaIndex (0,7,9),true,(165001/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 348, 328, 14, 334, 45, 34],⟨areaIndex (1,2,8),true,(153747/1000000)⟩⟩, .regular ⟨.polynomial 46,[40, 349, 51, 15, 335, 350, 35],⟨areaIndex (1,7,8),true,(110377/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[336, 12, 38, 16, 17, 350, 36],⟨areaIndex (1,8,9),true,(314707/1000000)⟩⟩, .regular ⟨.polynomial 35,[319, 16, 39, 352, 322, 351, 318],⟨areaIndex (4,7,8),true,(94497/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(94497/1000000)⟩, ⟨areaIndex (1,8,9),true,(314707/1000000)⟩, ⟨areaIndex (1,7,8),true,(110377/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(153747/1000000)⟩, ⟨areaIndex (0,7,9),true,(165001/1000000)⟩, ⟨areaIndex (3,7,9),true,(1609/15625)⟩,
   ⟨areaIndex (3,4,8),true,(227419/1000000)⟩, ⟨areaIndex (0,4,8),true,(52993/500000)⟩, ⟨areaIndex (1,4,5),true,(58411/500000)⟩,
   ⟨areaIndex (3,5,7),true,(87239/500000)⟩, ⟨areaIndex (0,1,4),true,(107829/1000000)⟩, ⟨areaIndex (0,8,9),true,(85241/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[9, 338, 321, 20, 326, 8, 42],⟨areaIndex (3,5,8),true,(32131/200000)⟩⟩, .regular ⟨.polynomial 37,[19, 332, 16, 22, 356, 335, 316],⟨areaIndex (0,2,7),true,(33827/200000)⟩⟩,
   .regular ⟨.polynomial 38,[340, 7, 42, 344, 21, 328, 27],⟨areaIndex (3,4,7),true,(195243/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 323, 341, 8, 47, 326, 19],⟨areaIndex (1,7,9),true,(231309/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 357, 338],⟨areaIndex (0,2,3),true,(71027/200000)⟩⟩, .regular ⟨.polynomial 17,[357, 12, 11],⟨areaIndex (0,3,4),true,(85281/200000)⟩⟩,
   .regular ⟨.polynomial 18,[358, 34, 5],⟨areaIndex (0,3,5),true,(191423/500000)⟩⟩, .regular ⟨.polynomial 19,[360, 11, 12],⟨areaIndex (0,3,9),true,(360977/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 346, 340],⟨areaIndex (1,2,4),true,(339747/1000000)⟩⟩, .regular ⟨.polynomial 21,[351, 11, 335],⟨areaIndex (1,3,8),true,(296377/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[348, 12, 10],⟨areaIndex (1,4,7),true,(148937/500000)⟩⟩, .regular ⟨.polynomial 48,[325, 7, 334],⟨areaIndex (1,4,7),false,(142499/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(142499/250000)⟩, ⟨areaIndex (1,4,7),true,(148937/500000)⟩, ⟨areaIndex (1,3,8),true,(296377/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(339747/1000000)⟩, ⟨areaIndex (0,3,9),true,(360977/1000000)⟩, ⟨areaIndex (0,3,5),true,(191423/500000)⟩,
   ⟨areaIndex (0,3,4),true,(85281/200000)⟩, ⟨areaIndex (0,2,3),true,(71027/200000)⟩, ⟨areaIndex (1,7,9),true,(231309/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(195243/1000000)⟩, ⟨areaIndex (0,2,7),true,(33827/200000)⟩, ⟨areaIndex (3,5,8),true,(32131/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[350, 326, 13],⟨areaIndex (4,8,9),false,(243299/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 336, 333],⟨areaIndex (4,8,9),true,(280497/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8],⟨areaIndex (0,1,3),false,(114719/200000)⟩⟩, .regular ⟨.polynomial 22,[33],⟨areaIndex (0,3,4),false,(63843/100000)⟩⟩,
   .regular ⟨.polynomial 23,[36],⟨areaIndex (0,1,4),false,(305683/1000000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (1,3,4),false,(892171/1000000)⟩⟩,
   .support 24 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [10, 3] ⟨areaIndex (1,3,9),true,(158577/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 361, 372, 42, 2, 3],⟨areaIndex (0,4,7),false,(60121/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 362, 373, 43, 13, 363],⟨areaIndex (3,5,7),true,(87297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 27, 28, 373, 5],⟨areaIndex (3,4,8),false,(109861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 22, 369, 29, 372, 26],⟨areaIndex (0,8,9),true,(170551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[49, 349, 25, 365, 361, 1],⟨areaIndex (4,7,8),false,(259839/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(259839/1000000)⟩, ⟨areaIndex (0,8,9),true,(170551/1000000)⟩, ⟨areaIndex (3,4,8),false,(109861/250000)⟩,
   ⟨areaIndex (3,5,7),true,(87297/500000)⟩, ⟨areaIndex (0,4,7),false,(60121/125000)⟩, ⟨areaIndex (1,3,9),true,(158577/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(892171/1000000)⟩, ⟨areaIndex (0,1,4),false,(305683/1000000)⟩, ⟨areaIndex (0,3,4),false,(63843/100000)⟩,
   ⟨areaIndex (0,1,3),false,(114719/200000)⟩, ⟨areaIndex (4,8,9),true,(280497/1000000)⟩, ⟨areaIndex (4,8,9),false,(243299/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 24, 26, 362, 379, 375, 37],⟨areaIndex (0,5,8),true,(32313/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[339, 11, 26, 363, 35, 375],⟨areaIndex (0,4,8),true,(10599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[340, 12, 27, 364, 8, 7],⟨areaIndex (1,3,8),false,(20123/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[341, 13, 28, 365, 341],⟨areaIndex (1,8,9),false,(65101/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[342, 14, 29, 366, 48, 355],⟨areaIndex (3,4,8),true,(113721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[313, 8, 360, 363, 387, 47, 384],⟨areaIndex (0,1,7),true,(87807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 350, 353, 30, 380, 7],⟨areaIndex (0,7,9),true,(33047/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[18, 351, 354, 31, 22, 34, 376],⟨areaIndex (1,2,7),true,(151769/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[358, 32],⟨areaIndex (1,3,4),true,(694347/1000000)⟩⟩, .regular ⟨.polynomial 1,[35, 353],⟨areaIndex (1,4,9),true,(710227/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 387, 376],⟨areaIndex (0,1,3),true,(180807/500000)⟩⟩, .regular ⟨.polynomial 42,[387, 9, 6],⟨areaIndex (0,3,4),true,(6663/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(6663/15625)⟩, ⟨areaIndex (0,1,3),true,(180807/500000)⟩, ⟨areaIndex (1,4,9),true,(710227/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(694347/1000000)⟩, ⟨areaIndex (1,2,7),true,(151769/1000000)⟩, ⟨areaIndex (0,7,9),true,(33047/200000)⟩,
   ⟨areaIndex (0,1,7),true,(87807/500000)⟩, ⟨areaIndex (3,4,8),true,(113721/500000)⟩, ⟨areaIndex (1,8,9),false,(65101/125000)⟩,
   ⟨areaIndex (1,3,8),false,(20123/40000)⟩, ⟨areaIndex (0,4,8),true,(10599/100000)⟩, ⟨areaIndex (0,5,8),true,(32313/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 42,[20, 388, 10],⟨areaIndex (3,4,8),false,(5493/12500)⟩⟩, .regular ⟨.polynomial 28,[389, 12, 36],⟨areaIndex (0,3,5),true,(382907/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[391, 7, 43],⟨areaIndex (0,3,9),true,(361211/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 386, 360],⟨areaIndex (0,5,7),true,(78813/250000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 9, 390, 387, 20],⟨areaIndex (0,8,9),true,(42651/250000)⟩⟩, .regular ⟨.polynomial 49,[6, 49, 396, 8, 356],⟨areaIndex (0,1,4),true,(107879/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 384, 395, 385, 27],⟨areaIndex (3,5,7),true,(43651/250000)⟩⟩, .regular ⟨.polynomial 43,[1, 371, 394, 10, 27],⟨areaIndex (1,4,5),true,(5843/50000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 30, 394, 382, 358],⟨areaIndex (0,4,8),true,(53003/500000)⟩⟩, .regular ⟨.polynomial 8,[12, 31, 383, 372, 359],⟨areaIndex (3,4,8),true,(227451/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[43, 366, 372, 369, 22],⟨areaIndex (3,7,9),true,(51583/500000)⟩⟩, .regular ⟨.polynomial 13,[397, 367, 6, 370, 34],⟨areaIndex (0,7,9),true,(33049/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(33049/200000)⟩, ⟨areaIndex (3,7,9),true,(51583/500000)⟩, ⟨areaIndex (3,4,8),true,(227451/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(53003/500000)⟩, ⟨areaIndex (1,4,5),true,(5843/50000)⟩, ⟨areaIndex (3,5,7),true,(43651/250000)⟩,
   ⟨areaIndex (0,1,4),true,(107879/1000000)⟩, ⟨areaIndex (0,8,9),true,(42651/250000)⟩, ⟨areaIndex (0,5,7),true,(78813/250000)⟩,
   ⟨areaIndex (0,3,9),true,(361211/1000000)⟩, ⟨areaIndex (0,3,5),true,(382907/1000000)⟩, ⟨areaIndex (3,4,8),false,(5493/12500)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 45,[39, 400, 380, 13, 386, 43, 32],⟨areaIndex (1,2,8),true,(153899/1000000)⟩⟩, .regular ⟨.polynomial 46,[38, 401, 49, 14, 387, 402, 33],⟨areaIndex (1,7,8),true,(55231/500000)⟩⟩,
   .regular ⟨.polynomial 34,[388, 11, 36, 15, 16, 402, 34],⟨areaIndex (1,8,9),true,(39369/125000)⟩⟩, .regular ⟨.polynomial 35,[371, 15, 37, 404, 374, 403, 370],⟨areaIndex (4,7,8),true,(94511/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 390, 373, 19, 378, 8, 40],⟨areaIndex (3,5,8),true,(160843/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 384, 15, 21, 408, 387, 368],⟨areaIndex (0,2,7),true,(169317/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[392, 7, 40, 396, 20, 380, 26],⟨areaIndex (3,4,7),true,(97667/500000)⟩⟩, .regular ⟨.polynomial 47,[22, 375, 393, 8, 45, 378, 18],⟨areaIndex (1,7,9),true,(231503/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 409, 390],⟨areaIndex (0,2,3),true,(355317/1000000)⟩⟩, .regular ⟨.polynomial 17,[409, 12, 11],⟨areaIndex (0,3,4),true,(426457/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[410, 33, 5],⟨areaIndex (0,3,5),true,(76619/200000)⟩⟩, .regular ⟨.polynomial 19,[412, 11, 12],⟨areaIndex (0,3,9),true,(361411/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(361411/1000000)⟩, ⟨areaIndex (0,3,5),true,(76619/200000)⟩, ⟨areaIndex (0,3,4),true,(426457/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(355317/1000000)⟩, ⟨areaIndex (1,7,9),true,(231503/1000000)⟩, ⟨areaIndex (3,4,7),true,(97667/500000)⟩,
   ⟨areaIndex (0,2,7),true,(169317/1000000)⟩, ⟨areaIndex (3,5,8),true,(160843/1000000)⟩, ⟨areaIndex (4,7,8),true,(94511/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(39369/125000)⟩, ⟨areaIndex (1,7,8),true,(55231/500000)⟩, ⟨areaIndex (1,2,8),true,(153899/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 20,[11, 398, 392],⟨areaIndex (1,2,4),true,(339899/1000000)⟩⟩, .regular ⟨.polynomial 21,[403, 11, 387],⟨areaIndex (1,3,8),true,(148231/500000)⟩⟩,
   .regular ⟨.polynomial 40,[400, 12, 10],⟨areaIndex (1,4,7),true,(297973/1000000)⟩⟩, .regular ⟨.polynomial 48,[377, 7, 386],⟨areaIndex (1,4,7),false,(284901/500000)⟩⟩,
   .regular ⟨.polynomial 50,[402, 378, 13],⟨areaIndex (4,8,9),false,(486353/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 388, 385],⟨areaIndex (4,8,9),true,(280511/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8],⟨areaIndex (0,1,3),false,(573543/1000000)⟩⟩, .regular ⟨.polynomial 22,[32],⟨areaIndex (0,3,4),false,(319193/500000)⟩⟩,
   .regular ⟨.polynomial 23,[35],⟨areaIndex (0,1,4),false,(305653/1000000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (1,3,4),false,(892121/1000000)⟩⟩,
   .support 24 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [10, 3] ⟨areaIndex (1,3,9),true,(79393/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 413, 424, 41, 2, 3],⟨areaIndex (0,4,7),false,(12023/25000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(12023/25000)⟩, ⟨areaIndex (1,3,9),true,(79393/500000)⟩, ⟨areaIndex (1,3,4),false,(892121/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(305653/1000000)⟩, ⟨areaIndex (0,3,4),false,(319193/500000)⟩, ⟨areaIndex (0,1,3),false,(573543/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(280511/1000000)⟩, ⟨areaIndex (4,8,9),false,(486353/1000000)⟩, ⟨areaIndex (1,4,7),false,(284901/500000)⟩,
   ⟨areaIndex (1,4,7),true,(297973/1000000)⟩, ⟨areaIndex (1,3,8),true,(148231/500000)⟩, ⟨areaIndex (1,2,4),true,(339899/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 414, 425, 42, 13, 415],⟨areaIndex (3,5,7),true,(3493/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 27, 28, 425, 5],⟨areaIndex (3,4,8),false,(21969/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 22, 421, 29, 424, 26],⟨areaIndex (0,8,9),true,(170629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[48, 401, 25, 417, 413, 1],⟨areaIndex (4,7,8),false,(129869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 24, 26, 414, 431, 427, 36],⟨areaIndex (0,5,8),true,(64637/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[391, 11, 26, 415, 35, 427],⟨areaIndex (0,4,8),true,(106007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[392, 12, 27, 416, 8, 7],⟨areaIndex (1,3,8),false,(50301/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[393, 13, 28, 417, 393],⟨areaIndex (1,8,9),false,(260397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[394, 14, 29, 418, 47, 407],⟨areaIndex (3,4,8),true,(113731/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[365, 8, 412, 415, 439, 46, 436],⟨areaIndex (0,1,7),true,(175627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 402, 405, 30, 432, 7],⟨areaIndex (0,7,9),true,(165333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[18, 403, 406, 31, 22, 34, 428],⟨areaIndex (1,2,7),true,(9491/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(9491/62500)⟩, ⟨areaIndex (0,7,9),true,(165333/1000000)⟩, ⟨areaIndex (0,1,7),true,(175627/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(113731/500000)⟩, ⟨areaIndex (1,8,9),false,(260397/500000)⟩, ⟨areaIndex (1,3,8),false,(50301/100000)⟩,
   ⟨areaIndex (0,4,8),true,(106007/1000000)⟩, ⟨areaIndex (0,5,8),true,(64637/500000)⟩, ⟨areaIndex (4,7,8),false,(129869/500000)⟩,
   ⟨areaIndex (0,8,9),true,(170629/1000000)⟩, ⟨areaIndex (3,4,8),false,(21969/50000)⟩, ⟨areaIndex (3,5,7),true,(3493/20000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 0,[410, 32],⟨areaIndex (1,3,4),true,(694361/1000000)⟩⟩, .regular ⟨.polynomial 1,[35, 405],⟨areaIndex (1,4,9),true,(88789/125000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 439, 428],⟨areaIndex (0,1,3),true,(361627/1000000)⟩⟩, .regular ⟨.polynomial 42,[439, 9, 6],⟨areaIndex (0,3,4),true,(426469/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 440, 10],⟨areaIndex (3,4,8),false,(439379/1000000)⟩⟩, .regular ⟨.polynomial 28,[441, 12, 36],⟨areaIndex (0,3,5),true,(383117/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[443, 7, 43],⟨areaIndex (0,3,9),true,(361499/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 438, 412],⟨areaIndex (0,5,7),true,(157637/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 9, 442, 439, 20],⟨areaIndex (0,8,9),true,(21331/125000)⟩⟩, .regular ⟨.polynomial 49,[6, 49, 448, 8, 408],⟨areaIndex (0,1,4),true,(21579/200000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 436, 447, 437, 27],⟨areaIndex (3,5,7),true,(87327/500000)⟩⟩, .regular ⟨.polynomial 43,[1, 423, 446, 10, 27],⟨areaIndex (1,4,5),true,(14609/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(14609/125000)⟩, ⟨areaIndex (3,5,7),true,(87327/500000)⟩, ⟨areaIndex (0,1,4),true,(21579/200000)⟩,
   ⟨areaIndex (0,8,9),true,(21331/125000)⟩, ⟨areaIndex (0,5,7),true,(157637/500000)⟩, ⟨areaIndex (0,3,9),true,(361499/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(383117/1000000)⟩, ⟨areaIndex (3,4,8),false,(439379/1000000)⟩, ⟨areaIndex (0,3,4),true,(426469/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(361627/1000000)⟩, ⟨areaIndex (1,4,9),true,(88789/125000)⟩, ⟨areaIndex (1,3,4),true,(694361/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 7,[2, 30, 446, 434, 410],⟨areaIndex (0,4,8),true,(26503/250000)⟩⟩, .regular ⟨.polynomial 8,[12, 31, 435, 424, 411],⟨areaIndex (3,4,8),true,(227467/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[43, 418, 424, 421, 22],⟨areaIndex (3,7,9),true,(51619/500000)⟩⟩, .regular ⟨.polynomial 13,[449, 419, 6, 422, 34],⟨areaIndex (0,7,9),true,(165337/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[39, 452, 432, 13, 438, 43, 32],⟨areaIndex (1,2,8),true,(3849/25000)⟩⟩, .regular ⟨.polynomial 46,[38, 453, 49, 14, 439, 454, 33],⟨areaIndex (1,7,8),true,(55247/500000)⟩⟩,
   .regular ⟨.polynomial 34,[440, 11, 36, 15, 16, 454, 34],⟨areaIndex (1,8,9),true,(157521/500000)⟩⟩, .regular ⟨.polynomial 35,[423, 15, 37, 456, 426, 455, 422],⟨areaIndex (4,7,8),true,(94517/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 442, 425, 19, 430, 8, 40],⟨areaIndex (3,5,8),true,(160911/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 436, 15, 21, 460, 439, 420],⟨areaIndex (0,2,7),true,(84693/500000)⟩⟩,
   .regular ⟨.polynomial 38,[444, 7, 40, 448, 20, 432, 26],⟨areaIndex (3,4,7),true,(19537/100000)⟩⟩, .regular ⟨.polynomial 47,[22, 427, 445, 8, 45, 430, 18],⟨areaIndex (1,7,9),true,(231571/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(231571/1000000)⟩, ⟨areaIndex (3,4,7),true,(19537/100000)⟩, ⟨areaIndex (0,2,7),true,(84693/500000)⟩,
   ⟨areaIndex (3,5,8),true,(160911/1000000)⟩, ⟨areaIndex (4,7,8),true,(94517/1000000)⟩, ⟨areaIndex (1,8,9),true,(157521/500000)⟩,
   ⟨areaIndex (1,7,8),true,(55247/500000)⟩, ⟨areaIndex (1,2,8),true,(3849/25000)⟩, ⟨areaIndex (0,7,9),true,(165337/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(51619/500000)⟩, ⟨areaIndex (3,4,8),true,(227467/1000000)⟩, ⟨areaIndex (0,4,8),true,(26503/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 39,[2, 461, 442],⟨areaIndex (0,2,3),true,(177693/500000)⟩⟩, .regular ⟨.polynomial 17,[461, 12, 11],⟨areaIndex (0,3,4),true,(426479/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[462, 33, 5],⟨areaIndex (0,3,5),true,(76637/200000)⟩⟩, .regular ⟨.polynomial 20,[10, 449, 443],⟨areaIndex (1,2,4),true,(8499/25000)⟩⟩,
   .regular ⟨.polynomial 21,[454, 10, 438],⟨areaIndex (1,3,8),true,(148247/500000)⟩⟩, .regular ⟨.polynomial 48,[427, 5, 436],⟨areaIndex (1,4,7),false,(284867/500000)⟩⟩,
   .regular ⟨.polynomial 50,[452, 428, 11],⟨areaIndex (4,8,9),false,(486263/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 438, 435],⟨areaIndex (4,8,9),true,(280517/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (0,1,3),false,(573521/1000000)⟩⟩, .regular ⟨.polynomial 22,[30],⟨areaIndex (0,3,4),false,(638373/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[33],⟨areaIndex (0,1,4),false,(305639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 461, 472, 37, 0, 1],⟨areaIndex (0,4,7),false,(240451/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(240451/500000)⟩, ⟨areaIndex (0,1,4),false,(305639/1000000)⟩, ⟨areaIndex (0,3,4),false,(638373/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(573521/1000000)⟩, ⟨areaIndex (4,8,9),true,(280517/1000000)⟩, ⟨areaIndex (4,8,9),false,(486263/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(284867/500000)⟩, ⟨areaIndex (1,3,8),true,(148247/500000)⟩, ⟨areaIndex (1,2,4),true,(8499/25000)⟩,
   ⟨areaIndex (0,3,5),true,(76637/200000)⟩, ⟨areaIndex (0,3,4),true,(426479/1000000)⟩, ⟨areaIndex (0,2,3),true,(177693/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 462, 473, 38, 9, 463],⟨areaIndex (3,5,7),true,(10917/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[3, 23, 24, 473, 3],⟨areaIndex (3,4,8),false,(439361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 18, 469, 25, 472, 22],⟨areaIndex (0,8,9),true,(170657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[44, 449, 21, 465, 461, 1],⟨areaIndex (4,7,8),false,(259703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[10, 20, 22, 462, 479, 475, 32],⟨areaIndex (0,5,8),true,(64641/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[439, 9, 22, 463, 31, 475],⟨areaIndex (0,4,8),true,(106013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[440, 10, 23, 464, 440],⟨areaIndex (1,8,9),false,(130197/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[441, 11, 24, 465, 42, 454],⟨areaIndex (3,4,8),true,(227471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[412, 7, 459, 462, 486, 41, 483],⟨areaIndex (0,1,7),true,(175631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[14, 449, 452, 25, 479, 6],⟨areaIndex (0,7,9),true,(165369/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[456, 26],⟨areaIndex (1,3,4),true,(694367/1000000)⟩⟩, .regular ⟨.polynomial 1,[29, 451],⟨areaIndex (1,4,9),true,(88793/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(88793/125000)⟩, ⟨areaIndex (1,3,4),true,(694367/1000000)⟩, ⟨areaIndex (0,7,9),true,(165369/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(175631/1000000)⟩, ⟨areaIndex (3,4,8),true,(227471/1000000)⟩, ⟨areaIndex (1,8,9),false,(130197/250000)⟩,
   ⟨areaIndex (0,4,8),true,(106013/1000000)⟩, ⟨areaIndex (0,5,8),true,(64641/500000)⟩, ⟨areaIndex (4,7,8),false,(259703/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(170657/1000000)⟩, ⟨areaIndex (3,4,8),false,(439361/1000000)⟩, ⟨areaIndex (3,5,7),true,(10917/62500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 27,[3, 485, 474],⟨areaIndex (0,1,3),true,(361631/1000000)⟩⟩, .regular ⟨.polynomial 42,[485, 7, 5],⟨areaIndex (0,3,4),true,(106621/250000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 486, 8],⟨areaIndex (3,4,8),false,(1373/3125)⟩⟩, .regular ⟨.polynomial 28,[487, 10, 30],⟨areaIndex (0,3,5),true,(383193/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[489, 6, 37],⟨areaIndex (0,3,9),true,(361607/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 7, 487, 484, 17],⟨areaIndex (0,8,9),true,(34133/200000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 42, 493, 7, 453],⟨areaIndex (0,1,4),true,(107901/1000000)⟩⟩, .regular ⟨.polynomial 51,[21, 454, 6, 467, 8],⟨areaIndex (0,3,5),false,(13467/15625)⟩⟩,
   .regular ⟨.polynomial 33,[4, 482, 493, 483, 23],⟨areaIndex (3,5,7),true,(174673/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 469, 492, 10, 23],⟨areaIndex (1,4,5),true,(29219/250000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 26, 492, 480, 456],⟨areaIndex (0,4,8),true,(21203/200000)⟩⟩, .regular ⟨.polynomial 8,[12, 27, 481, 470, 457],⟨areaIndex (3,4,8),true,(227473/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(227473/1000000)⟩, ⟨areaIndex (0,4,8),true,(21203/200000)⟩, ⟨areaIndex (1,4,5),true,(29219/250000)⟩,
   ⟨areaIndex (3,5,7),true,(174673/1000000)⟩, ⟨areaIndex (0,3,5),false,(13467/15625)⟩, ⟨areaIndex (0,1,4),true,(107901/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(34133/200000)⟩, ⟨areaIndex (0,3,9),true,(361607/1000000)⟩, ⟨areaIndex (0,3,5),true,(383193/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(1373/3125)⟩, ⟨areaIndex (0,3,4),true,(106621/250000)⟩, ⟨areaIndex (0,1,3),true,(361631/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 44,[37, 464, 470, 467, 20],⟨areaIndex (3,7,9),true,(20653/200000)⟩⟩, .regular ⟨.polynomial 13,[495, 465, 7, 468, 30],⟨areaIndex (0,7,9),true,(165371/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[34, 498, 478, 13, 484, 37, 28],⟨areaIndex (1,2,8),true,(153983/1000000)⟩⟩, .regular ⟨.polynomial 34,[485, 10, 31, 14, 15, 499, 29],⟨areaIndex (1,8,9),true,(157537/500000)⟩⟩,
   .regular ⟨.polynomial 35,[468, 14, 32, 501, 471, 500, 467],⟨areaIndex (4,7,8),true,(94519/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 487, 470, 18, 475, 7, 35],⟨areaIndex (3,5,8),true,(32187/200000)⟩⟩,
   .regular ⟨.polynomial 38,[488, 5, 34, 492, 18, 476, 23],⟨areaIndex (3,4,7),true,(24423/125000)⟩⟩, .regular ⟨.polynomial 47,[20, 471, 489, 6, 38, 474, 16],⟨areaIndex (1,7,9),true,(46319/200000)⟩⟩,
   .regular ⟨.polynomial 17,[504, 9, 8],⟨areaIndex (0,3,4),true,(53311/125000)⟩⟩, .regular ⟨.polynomial 18,[505, 28, 3],⟨areaIndex (0,3,5),true,(383217/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[507, 8, 9],⟨areaIndex (0,3,9),true,(90409/250000)⟩⟩, .regular ⟨.polynomial 20,[8, 493, 487],⟨areaIndex (1,2,4),true,(339983/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(339983/1000000)⟩, ⟨areaIndex (0,3,9),true,(90409/250000)⟩, ⟨areaIndex (0,3,5),true,(383217/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(53311/125000)⟩, ⟨areaIndex (1,7,9),true,(46319/200000)⟩, ⟨areaIndex (3,4,7),true,(24423/125000)⟩,
   ⟨areaIndex (3,5,8),true,(32187/200000)⟩, ⟨areaIndex (4,7,8),true,(94519/1000000)⟩, ⟨areaIndex (1,8,9),true,(157537/500000)⟩,
   ⟨areaIndex (1,2,8),true,(153983/1000000)⟩, ⟨areaIndex (0,7,9),true,(165371/1000000)⟩, ⟨areaIndex (3,7,9),true,(20653/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 50,[494, 470, 8],⟨areaIndex (4,8,9),false,(486231/1000000)⟩⟩, .regular ⟨.polynomial 52,[483, 12, 477],⟨areaIndex (3,8,9),true,(57853/200000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (0,1,3),false,(71689/125000)⟩⟩, .regular ⟨.polynomial 22,[26],⟨areaIndex (0,3,4),false,(638369/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[29],⟨areaIndex (0,1,4),false,(305633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 503, 514, 32, 0, 1],⟨areaIndex (0,4,7),false,(7514/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[0, 13, 509, 19, 512, 16],⟨areaIndex (0,8,9),true,(42667/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[6, 483, 486, 14, 513, 0],⟨areaIndex (0,7,9),true,(82691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[7, 484, 487, 15, 8, 17, 509],⟨areaIndex (1,2,7),true,(151903/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(151903/1000000)⟩, ⟨areaIndex (0,7,9),true,(82691/500000)⟩, ⟨areaIndex (0,8,9),true,(42667/250000)⟩,
   ⟨areaIndex (0,4,7),false,(7514/15625)⟩, ⟨areaIndex (0,1,4),false,(305633/1000000)⟩, ⟨areaIndex (0,3,4),false,(638369/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(71689/125000)⟩, ⟨areaIndex (3,8,9),true,(57853/200000)⟩, ⟨areaIndex (4,8,9),false,(486231/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(383217/1000000)⟩, ⟨areaIndex (0,3,5),false,(13467/15625)⟩, ⟨areaIndex (0,3,9),true,(90409/250000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(82691/500000)⟩,
   ⟨areaIndex (0,8,9),true,(42667/250000)⟩, ⟨areaIndex (1,2,4),true,(339983/1000000)⟩, ⟨areaIndex (1,2,7),true,(151903/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(694367/1000000)⟩, ⟨areaIndex (1,4,9),true,(88793/125000)⟩, ⟨areaIndex (1,7,9),true,(46319/200000)⟩,
   ⟨areaIndex (1,8,9),true,(157537/500000)⟩, ⟨areaIndex (3,4,7),true,(24423/125000)⟩, ⟨areaIndex (3,5,8),true,(32187/200000)⟩,
   ⟨areaIndex (3,7,9),true,(20653/200000)⟩, ⟨areaIndex (3,8,9),true,(57853/200000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmpStage0
