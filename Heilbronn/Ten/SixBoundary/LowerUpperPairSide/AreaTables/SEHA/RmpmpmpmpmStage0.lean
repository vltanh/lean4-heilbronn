module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(515149/1000000)), ((21139/200000),(510329/1000000)), ((222839/500000),(881577/1000000)), ((118469/250000),(907/1000)), ((21139/200000),(8244/15625)), ((12577/25000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((829/2000),(86881/100000)), ((60071/200000),(187353/250000)), ((39739/200000),(63251/100000)), ((148181/500000),(820587/1000000)), ((816039/1000000),(1)), ((119863/1000000),(136341/250000))]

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
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(621882875169/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(479275973/500000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(715121928979/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(97812882657/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (621882875169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (479275973/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (715121928979/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (97812882657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (1,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 1 2 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 1 4 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 4 5 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 3 5 7 8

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

def relation20 : Relation := .affine (1,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (4,5,7,9)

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

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (0,5,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (4,5,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 3 4 7 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 7 1 4 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (4,7,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 0 3 1 4 7 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 7 9 1 3 4 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,4,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,4,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,4,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 18],⟨areaIndex (4,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[6, 30, 21],⟨areaIndex (1,4,7),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 30, 14],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[49, 33, 46, 35, 11],⟨areaIndex (1,2,5),true,(102347/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 33, 44, 34, 12],⟨areaIndex (3,5,7),true,(15817/125000)⟩⟩, .regular ⟨.polynomial 5,[49, 20, 42, 32, 11],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 18, 42, 34, 8],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 7,[38, 19, 35, 26, 9],⟨areaIndex (3,4,8),true,(226181/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 34, 49, 4, 12],⟨areaIndex (0,2,5),true,(94021/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 18, 42, 21, 8],⟨areaIndex (0,8,9),true,(121327/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 19, 0, 23, 10],⟨areaIndex (0,7,9),true,(15241/125000)⟩⟩, .regular ⟨.polynomial 11,[6, 57, 35, 56, 36, 54, 12],⟨areaIndex (0,1,7),true,(51253/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(51253/500000)⟩, ⟨areaIndex (0,7,9),true,(15241/125000)⟩, ⟨areaIndex (0,8,9),true,(121327/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(94021/1000000)⟩, ⟨areaIndex (3,4,8),true,(226181/1000000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩,
   ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (3,5,7),true,(15817/125000)⟩, ⟨areaIndex (1,2,5),true,(102347/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,4,7),false,(141661/200000)⟩, ⟨areaIndex (4,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 50, 24, 57, 39, 51, 9],⟨areaIndex (0,3,4),true,(161141/500000)⟩⟩, .regular ⟨.polynomial 13,[23, 0, 26, 54, 28, 53, 20],⟨areaIndex (4,5,7),true,(20801/200000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 42, 25, 45, 32, 8, 12],⟨areaIndex (3,5,8),true,(121763/1000000)⟩⟩, .regular ⟨.polynomial 15,[59, 24, 42, 48, 57, 29, 21],⟨areaIndex (1,7,8),true,(18967/200000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 56, 45],⟨areaIndex (0,1,3),true,(144253/500000)⟩⟩, .regular ⟨.polynomial 17,[56, 10, 9],⟨areaIndex (0,3,4),true,(16973/40000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 52, 3],⟨areaIndex (0,3,5),true,(307763/1000000)⟩⟩, .regular ⟨.polynomial 19,[59, 8, 36],⟨areaIndex (0,3,9),true,(38491/125000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 4, 38],⟨areaIndex (1,3,8),true,(56167/200000)⟩⟩, .regular ⟨.polynomial 21,[7, 34, 31],⟨areaIndex (4,5,9),true,(58001/200000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (0,1,3),false,(23027/40000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (0,3,4),false,(355747/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(355747/500000)⟩, ⟨areaIndex (0,1,3),false,(23027/40000)⟩, ⟨areaIndex (4,5,9),true,(58001/200000)⟩,
   ⟨areaIndex (1,3,8),true,(56167/200000)⟩, ⟨areaIndex (0,3,9),true,(38491/125000)⟩, ⟨areaIndex (0,3,5),true,(307763/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(16973/40000)⟩, ⟨areaIndex (0,1,3),true,(144253/500000)⟩, ⟨areaIndex (1,7,8),true,(18967/200000)⟩,
   ⟨areaIndex (3,5,8),true,(121763/1000000)⟩, ⟨areaIndex (4,5,7),true,(20801/200000)⟩, ⟨areaIndex (0,3,4),true,(161141/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[55],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (3,4,9),false,(147533/250000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [6, 3] ⟨areaIndex (1,3,9),true,(134647/1000000)⟩, .regular ⟨.polynomial 26,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 57, 68, 16, 3, 4],⟨areaIndex (0,4,7),false,(265523/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 58, 69, 17, 73, 34],⟨areaIndex (1,4,7),false,(294141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[7, 59, 70, 18, 21, 26, 2],⟨areaIndex (2,5,7),false,(582227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 60, 71, 19, 12, 61],⟨areaIndex (3,5,7),true,(80917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 46, 65, 25, 68, 21],⟨areaIndex (0,8,9),true,(72839/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, false⟩,[38, 25, 61, 12, 6, 60],⟨areaIndex (1,8,9),true,(3624/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, false⟩,[39, 26, 62, 13, 37, 8],⟨areaIndex (3,8,9),false,(297499/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[40, 27, 63, 14, 37, 54],⟨areaIndex (4,8,9),false,(510799/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(510799/1000000)⟩, ⟨areaIndex (3,8,9),false,(297499/500000)⟩, ⟨areaIndex (1,8,9),true,(3624/15625)⟩,
   ⟨areaIndex (0,8,9),true,(72839/500000)⟩, ⟨areaIndex (3,5,7),true,(80917/500000)⟩, ⟨areaIndex (2,5,7),false,(582227/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(294141/500000)⟩, ⟨areaIndex (0,4,7),false,(265523/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,3,9),true,(134647/1000000)⟩, ⟨areaIndex (3,4,9),false,(147533/250000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 50, 20, 64, 79, 73, 71],⟨areaIndex (0,5,8),true,(30601/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[39, 49, 3, 65, 42, 10],⟨areaIndex (1,3,8),false,(508303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 6, 62, 63, 84, 21, 81],⟨areaIndex (0,1,7),true,(153139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 50, 61, 62, 65, 7],⟨areaIndex (3,5,8),true,(136703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[5, 49, 57, 58, 61, 56, 18],⟨areaIndex (4,5,7),true,(7737/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[5, 50, 54, 55, 77, 8],⟨areaIndex (0,7,9),true,(76439/500000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 51],⟨areaIndex (1,4,9),true,(138937/200000)⟩⟩, .regular ⟨.polynomial 28,[4, 83, 72],⟨areaIndex (0,1,3),true,(339139/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[83, 7, 4],⟨areaIndex (0,3,5),true,(352107/1000000)⟩⟩, .regular ⟨.polynomial 30,[85, 3, 62],⟨areaIndex (0,3,9),true,(169439/500000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 79, 57],⟨areaIndex (0,5,7),true,(77101/250000)⟩⟩, .regular ⟨.polynomial 32,[6, 60, 57],⟨areaIndex (4,5,9),true,(9681/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(9681/31250)⟩, ⟨areaIndex (0,5,7),true,(77101/250000)⟩, ⟨areaIndex (0,3,9),true,(169439/500000)⟩,
   ⟨areaIndex (0,3,5),true,(352107/1000000)⟩, ⟨areaIndex (0,1,3),true,(339139/1000000)⟩, ⟨areaIndex (1,4,9),true,(138937/200000)⟩,
   ⟨areaIndex (0,7,9),true,(76439/500000)⟩, ⟨areaIndex (4,5,7),true,(7737/62500)⟩, ⟨areaIndex (3,5,8),true,(136703/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(153139/1000000)⟩, ⟨areaIndex (1,3,8),false,(508303/1000000)⟩, ⟨areaIndex (0,5,8),true,(30601/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[41, 6, 84, 81, 19],⟨areaIndex (0,8,9),true,(75903/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 78, 89, 79, 26],⟨areaIndex (3,5,7),true,(84499/500000)⟩⟩,
   .regular ⟨.polynomial 5,[94, 2, 87, 7, 56],⟨areaIndex (1,4,5),true,(55303/500000)⟩⟩, .regular ⟨.polynomial 10,[87, 60, 2, 64, 15],⟨areaIndex (0,7,9),true,(153993/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[80, 6, 64, 8, 9, 91, 28],⟨areaIndex (1,8,9),true,(53617/200000)⟩⟩, .regular ⟨.polynomial 13,[63, 35, 66, 8, 5, 93, 60],⟨areaIndex (4,5,7),true,(128337/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[63, 36, 66, 94, 67, 93, 61],⟨areaIndex (4,7,8),true,(18817/200000)⟩⟩, .regular ⟨.polynomial 14,[5, 83, 66, 86, 73, 4, 25],⟨areaIndex (3,5,8),true,(76957/500000)⟩⟩,
   .regular ⟨.polynomial 35,[84, 73, 68, 85, 13, 74, 53],⟨areaIndex (3,4,7),true,(18993/100000)⟩⟩, .regular ⟨.polynomial 15,[101, 66, 14, 90, 99, 2, 63],⟨areaIndex (1,7,8),true,(23757/250000)⟩⟩,
   .regular ⟨.polynomial 18,[97, 21, 2],⟨areaIndex (0,3,5),true,(184659/500000)⟩⟩, .regular ⟨.polynomial 19,[99, 7, 76],⟨areaIndex (0,3,9),true,(339993/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(339993/1000000)⟩, ⟨areaIndex (0,3,5),true,(184659/500000)⟩, ⟨areaIndex (1,7,8),true,(23757/250000)⟩,
   ⟨areaIndex (3,4,7),true,(18993/100000)⟩, ⟨areaIndex (3,5,8),true,(76957/500000)⟩, ⟨areaIndex (4,7,8),true,(18817/200000)⟩,
   ⟨areaIndex (4,5,7),true,(128337/1000000)⟩, ⟨areaIndex (1,8,9),true,(53617/200000)⟩, ⟨areaIndex (0,7,9),true,(153993/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(55303/500000)⟩, ⟨areaIndex (3,5,7),true,(84499/500000)⟩, ⟨areaIndex (0,8,9),true,(75903/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[89, 2, 78],⟨areaIndex (1,3,8),true,(70257/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 74, 71],⟨areaIndex (4,5,9),true,(314337/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 75, 71],⟨areaIndex (4,8,9),true,(56017/200000)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (0,3,4),false,(660861/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (3,4,9),false,(2829/5000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [5, 42] ⟨areaIndex (1,3,9),true,(37167/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[43, 95, 106, 27, 41, 2],⟨areaIndex (0,4,7),false,(124193/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[44, 96, 107, 28, 8, 97],⟨areaIndex (3,5,7),true,(85889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[4, 60, 61, 107, 4],⟨areaIndex (3,4,8),false,(462717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 14, 102, 62, 105, 17],⟨areaIndex (0,8,9),true,(40629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, false⟩,[75, 62, 98, 9, 73, 5],⟨areaIndex (3,8,9),false,(9177/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[76, 63, 99, 10, 73, 90],⟨areaIndex (4,8,9),false,(255303/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(255303/500000)⟩, ⟨areaIndex (3,8,9),false,(9177/15625)⟩, ⟨areaIndex (0,8,9),true,(40629/250000)⟩,
   ⟨areaIndex (3,4,8),false,(462717/1000000)⟩, ⟨areaIndex (3,5,7),true,(85889/500000)⟩, ⟨areaIndex (0,4,7),false,(124193/250000)⟩,
   ⟨areaIndex (1,3,9),true,(37167/250000)⟩, ⟨areaIndex (3,4,9),false,(2829/5000)⟩, ⟨areaIndex (0,3,4),false,(660861/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(56017/200000)⟩, ⟨areaIndex (4,5,9),true,(314337/1000000)⟩, ⟨areaIndex (1,3,8),true,(70257/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[34, 90, 14, 101, 100, 3],⟨areaIndex (4,7,8),false,(276383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[43, 18, 15, 101, 116, 110, 26],⟨areaIndex (0,5,8),true,(31763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[76, 11, 21, 102, 118, 110],⟨areaIndex (0,4,8),true,(13159/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[77, 12, 22, 103, 80, 9],⟨areaIndex (1,3,8),false,(3161/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[78, 13, 23, 104, 78],⟨areaIndex (1,8,9),false,(26061/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[79, 14, 24, 105, 108, 96],⟨areaIndex (3,4,8),true,(227023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[50, 10, 102, 103, 124, 34, 121],⟨areaIndex (0,1,7),true,(84357/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,4, true⟩,[8, 88, 96, 97, 110, 107, 36],⟨areaIndex (1,4,7),true,(141719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[8, 89, 93, 25, 116, 10],⟨areaIndex (0,7,9),true,(78001/500000)⟩⟩, .regular ⟨.polynomial 27,[23, 90],⟨areaIndex (1,4,9),true,(347439/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 122, 111],⟨areaIndex (0,1,3),true,(177357/500000)⟩⟩, .regular ⟨.polynomial 37,[122, 8, 5],⟨areaIndex (0,3,4),true,(85059/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(85059/200000)⟩, ⟨areaIndex (0,1,3),true,(177357/500000)⟩, ⟨areaIndex (1,4,9),true,(347439/500000)⟩,
   ⟨areaIndex (0,7,9),true,(78001/500000)⟩, ⟨areaIndex (1,4,7),true,(141719/500000)⟩, ⟨areaIndex (0,1,7),true,(84357/500000)⟩,
   ⟨areaIndex (3,4,8),true,(227023/1000000)⟩, ⟨areaIndex (1,8,9),false,(26061/50000)⟩, ⟨areaIndex (1,3,8),false,(3161/6250)⟩,
   ⟨areaIndex (0,4,8),true,(13159/125000)⟩, ⟨areaIndex (0,5,8),true,(31763/250000)⟩, ⟨areaIndex (4,7,8),false,(276383/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 37,[20, 123, 9],⟨areaIndex (3,4,8),false,(462589/1000000)⟩⟩, .regular ⟨.polynomial 29,[124, 11, 29],⟨areaIndex (0,3,5),true,(186983/500000)⟩⟩,
   .regular ⟨.polynomial 30,[126, 5, 103],⟨areaIndex (0,3,9),true,(171001/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 120, 98],⟨areaIndex (0,5,7),true,(78263/250000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 7, 124, 121, 21],⟨areaIndex (0,8,9),true,(162981/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 118, 129, 119, 66],⟨areaIndex (3,5,7),true,(172529/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[134, 111, 127, 121, 26],⟨areaIndex (1,4,5),true,(112537/1000000)⟩⟩, .regular ⟨.polynomial 39,[34, 100, 109, 104, 18],⟨areaIndex (3,7,9),true,(47601/500000)⟩⟩,
   .regular ⟨.polynomial 10,[128, 101, 3, 105, 20],⟨areaIndex (0,7,9),true,(156087/1000000)⟩⟩, .regular ⟨.polynomial 40,[13, 132, 38, 10, 121, 133, 29],⟨areaIndex (1,7,8),true,(51737/500000)⟩⟩,
   .regular ⟨.polynomial 12,[122, 7, 31, 11, 12, 133, 30],⟨areaIndex (1,8,9),true,(296249/1000000)⟩⟩, .regular ⟨.polynomial 34,[104, 11, 32, 135, 108, 134, 102],⟨areaIndex (4,7,8),true,(11791/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(11791/125000)⟩, ⟨areaIndex (1,8,9),true,(296249/1000000)⟩, ⟨areaIndex (1,7,8),true,(51737/500000)⟩,
   ⟨areaIndex (0,7,9),true,(156087/1000000)⟩, ⟨areaIndex (3,7,9),true,(47601/500000)⟩, ⟨areaIndex (1,4,5),true,(112537/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(172529/1000000)⟩, ⟨areaIndex (0,8,9),true,(162981/1000000)⟩, ⟨areaIndex (0,5,7),true,(78263/250000)⟩,
   ⟨areaIndex (0,3,9),true,(171001/500000)⟩, ⟨areaIndex (0,3,5),true,(186983/500000)⟩, ⟨areaIndex (3,4,8),false,(462589/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 14,[6, 124, 107, 127, 114, 5, 66],⟨areaIndex (3,5,8),true,(77389/500000)⟩⟩, .regular ⟨.polynomial 35,[125, 5, 34, 126, 15, 115, 20],⟨areaIndex (3,4,7),true,(95473/500000)⟩⟩,
   .regular ⟨.polynomial 41,[129, 107, 126, 6, 37, 111, 13],⟨areaIndex (1,7,9),true,(215161/1000000)⟩⟩, .regular ⟨.polynomial 18,[138, 25, 2],⟨areaIndex (0,3,5),true,(37483/100000)⟩⟩,
   .regular ⟨.polynomial 19,[140, 7, 8],⟨areaIndex (0,3,9),true,(344289/1000000)⟩⟩, .regular ⟨.polynomial 20,[130, 7, 119],⟨areaIndex (1,3,8),true,(144737/500000)⟩⟩,
   .regular ⟨.polynomial 42,[130, 8, 6],⟨areaIndex (1,4,7),true,(145401/500000)⟩⟩, .regular ⟨.polynomial 43,[105, 4, 116],⟨areaIndex (1,4,7),false,(18317/31250)⟩⟩,
   .regular ⟨.polynomial 36,[8, 117, 113],⟨areaIndex (4,8,9),true,(35041/125000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (0,1,3),false,(114941/200000)⟩⟩,
   .regular ⟨.polynomial 22,[23],⟨areaIndex (0,3,4),false,(322643/500000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [6, 1] ⟨areaIndex (1,3,9),true,(18859/125000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(18859/125000)⟩, ⟨areaIndex (0,3,4),false,(322643/500000)⟩, ⟨areaIndex (0,1,3),false,(114941/200000)⟩,
   ⟨areaIndex (4,8,9),true,(35041/125000)⟩, ⟨areaIndex (1,4,7),false,(18317/31250)⟩, ⟨areaIndex (1,4,7),true,(145401/500000)⟩,
   ⟨areaIndex (1,3,8),true,(144737/500000)⟩, ⟨areaIndex (0,3,9),true,(344289/1000000)⟩, ⟨areaIndex (0,3,5),true,(37483/100000)⟩,
   ⟨areaIndex (1,7,9),true,(215161/1000000)⟩, ⟨areaIndex (3,4,7),true,(95473/500000)⟩, ⟨areaIndex (3,5,8),true,(77389/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 137, 148, 29, 83, 1],⟨areaIndex (0,4,7),false,(485961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 138, 149, 30, 9, 139],⟨areaIndex (3,5,7),true,(1081/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[3, 32, 35, 149, 3],⟨areaIndex (3,4,8),false,(223507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 15, 144, 36, 147, 18],⟨areaIndex (0,8,9),true,(1333/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[117, 34, 140, 10, 114, 131],⟨areaIndex (4,8,9),false,(6277/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[37, 131, 19, 142, 141, 2],⟨areaIndex (4,7,8),false,(132759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[10, 18, 20, 142, 157, 151, 26],⟨areaIndex (0,5,8),true,(63957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[117, 10, 20, 143, 159, 151],⟨areaIndex (0,4,8),true,(105301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[118, 11, 21, 144, 121, 8],⟨areaIndex (1,3,8),false,(63161/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[119, 12, 22, 145, 119],⟨areaIndex (1,8,9),false,(520977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[120, 13, 23, 146, 149, 137],⟨areaIndex (3,4,8),true,(227211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[91, 9, 143, 144, 165, 36, 162],⟨areaIndex (0,1,7),true,(34701/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(34701/200000)⟩, ⟨areaIndex (3,4,8),true,(227211/1000000)⟩, ⟨areaIndex (1,8,9),false,(520977/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(63161/125000)⟩, ⟨areaIndex (0,4,8),true,(105301/1000000)⟩, ⟨areaIndex (0,5,8),true,(63957/500000)⟩,
   ⟨areaIndex (4,7,8),false,(132759/500000)⟩, ⟨areaIndex (4,8,9),false,(6277/12500)⟩, ⟨areaIndex (0,8,9),true,(1333/8000)⟩,
   ⟨areaIndex (3,4,8),false,(223507/500000)⟩, ⟨areaIndex (3,5,7),true,(1081/6250)⟩, ⟨areaIndex (0,4,7),false,(485961/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[7, 129, 133, 24, 156, 8],⟨areaIndex (0,7,9),true,(159387/1000000)⟩⟩, .regular ⟨.polynomial 0,[139, 25],⟨areaIndex (1,3,4),true,(347089/500000)⟩⟩,
   .regular ⟨.polynomial 27,[28, 131],⟨areaIndex (1,4,9),true,(175831/250000)⟩⟩, .regular ⟨.polynomial 28,[3, 163, 152],⟨areaIndex (0,1,3),true,(71901/200000)⟩⟩,
   .regular ⟨.polynomial 37,[163, 8, 5],⟨areaIndex (0,3,4),true,(53189/125000)⟩⟩, .regular ⟨.polynomial 37,[18, 164, 9],⟨areaIndex (3,4,8),false,(89397/200000)⟩⟩,
   .regular ⟨.polynomial 29,[165, 11, 29],⟨areaIndex (0,3,5),true,(93923/250000)⟩⟩, .regular ⟨.polynomial 30,[167, 6, 35],⟨areaIndex (0,3,9),true,(347589/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 161, 139],⟨areaIndex (0,5,7),true,(156957/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 8, 165, 162, 20],⟨areaIndex (0,8,9),true,(3347/20000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 39, 173, 8, 134],⟨areaIndex (0,1,4),true,(53029/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 160, 171, 161, 25],⟨areaIndex (3,5,7),true,(173099/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(173099/1000000)⟩, ⟨areaIndex (0,1,4),true,(53029/500000)⟩, ⟨areaIndex (0,8,9),true,(3347/20000)⟩,
   ⟨areaIndex (0,5,7),true,(156957/500000)⟩, ⟨areaIndex (0,3,9),true,(347589/1000000)⟩, ⟨areaIndex (0,3,5),true,(93923/250000)⟩,
   ⟨areaIndex (3,4,8),false,(89397/200000)⟩, ⟨areaIndex (0,3,4),true,(53189/125000)⟩, ⟨areaIndex (0,1,3),true,(71901/200000)⟩,
   ⟨areaIndex (1,4,9),true,(175831/250000)⟩, ⟨areaIndex (1,3,4),true,(347089/500000)⟩, ⟨areaIndex (0,7,9),true,(159387/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 38,[1, 153, 169, 10, 25],⟨areaIndex (1,4,5),true,(115331/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 28, 169, 161, 135],⟨areaIndex (0,4,8),true,(52707/500000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 29, 162, 153, 136],⟨areaIndex (3,4,8),true,(227267/1000000)⟩⟩, .regular ⟨.polynomial 39,[37, 144, 153, 148, 21],⟨areaIndex (3,7,9),true,(49727/500000)⟩⟩,
   .regular ⟨.polynomial 10,[172, 145, 6, 149, 23],⟨areaIndex (0,7,9),true,(159521/1000000)⟩⟩, .regular ⟨.polynomial 40,[34, 176, 41, 13, 165, 177, 30],⟨areaIndex (1,7,8),true,(53933/500000)⟩⟩,
   .regular ⟨.polynomial 12,[166, 10, 33, 14, 15, 177, 31],⟨areaIndex (1,8,9),true,(307637/1000000)⟩⟩, .regular ⟨.polynomial 34,[148, 14, 34, 179, 152, 178, 146],⟨areaIndex (4,7,8),true,(47191/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 168, 151, 18, 158, 7, 36],⟨areaIndex (3,5,8),true,(2436/15625)⟩⟩, .regular ⟨.polynomial 35,[169, 5, 36, 170, 18, 159, 23],⟨areaIndex (3,4,7),true,(96673/500000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 151, 170, 6, 40, 155, 16],⟨areaIndex (1,7,9),true,(225351/1000000)⟩⟩, .regular ⟨.polynomial 17,[182, 9, 8],⟨areaIndex (0,3,4),true,(425681/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(425681/1000000)⟩, ⟨areaIndex (1,7,9),true,(225351/1000000)⟩, ⟨areaIndex (3,4,7),true,(96673/500000)⟩,
   ⟨areaIndex (3,5,8),true,(2436/15625)⟩, ⟨areaIndex (4,7,8),true,(47191/500000)⟩, ⟨areaIndex (1,8,9),true,(307637/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(53933/500000)⟩, ⟨areaIndex (0,7,9),true,(159521/1000000)⟩, ⟨areaIndex (3,7,9),true,(49727/500000)⟩,
   ⟨areaIndex (3,4,8),true,(227267/1000000)⟩, ⟨areaIndex (0,4,8),true,(52707/500000)⟩, ⟨areaIndex (1,4,5),true,(115331/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[183, 29, 3],⟨areaIndex (0,3,5),true,(188409/500000)⟩⟩, .regular ⟨.polynomial 19,[185, 8, 9],⟨areaIndex (0,3,9),true,(14079/40000)⟩⟩,
   .regular ⟨.polynomial 20,[175, 8, 164],⟨areaIndex (1,3,8),true,(146933/500000)⟩⟩, .regular ⟨.polynomial 42,[175, 9, 7],⟨areaIndex (1,4,7),true,(18453/62500)⟩⟩,
   .regular ⟨.polynomial 43,[150, 5, 161],⟨areaIndex (1,4,7),false,(287977/500000)⟩⟩, .regular ⟨.polynomial 45,[177, 151, 10],⟨areaIndex (4,8,9),false,(123417/250000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 163, 159],⟨areaIndex (4,8,9),true,(140191/500000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(574319/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[28],⟨areaIndex (0,3,4),false,(128099/200000)⟩⟩, .regular ⟨.polynomial 23,[31],⟨areaIndex (0,1,4),false,(152911/500000)⟩⟩,
   .regular ⟨.polynomial 23,[23],⟨areaIndex (1,3,4),false,(446971/500000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 3] ⟨areaIndex (1,3,9),true,(154373/1000000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(154373/1000000)⟩, ⟨areaIndex (1,3,4),false,(446971/500000)⟩, ⟨areaIndex (0,1,4),false,(152911/500000)⟩,
   ⟨areaIndex (0,3,4),false,(128099/200000)⟩, ⟨areaIndex (0,1,3),false,(574319/1000000)⟩, ⟨areaIndex (4,8,9),true,(140191/500000)⟩,
   ⟨areaIndex (4,8,9),false,(123417/250000)⟩, ⟨areaIndex (1,4,7),false,(287977/500000)⟩, ⟨areaIndex (1,4,7),true,(18453/62500)⟩,
   ⟨areaIndex (1,3,8),true,(146933/500000)⟩, ⟨areaIndex (0,3,9),true,(14079/40000)⟩, ⟨areaIndex (0,3,5),true,(188409/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 185, 196, 36, 2, 3],⟨areaIndex (0,4,7),false,(241293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 186, 197, 37, 12, 187],⟨areaIndex (3,5,7),true,(86699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 23, 24, 197, 5],⟨areaIndex (3,4,8),false,(442081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 19, 192, 25, 195, 22],⟨areaIndex (0,8,9),true,(168587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[43, 178, 22, 189, 188, 1],⟨areaIndex (4,7,8),false,(262231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 21, 23, 189, 204, 198, 32],⟨areaIndex (0,5,8),true,(128671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[164, 11, 23, 190, 31, 198],⟨areaIndex (0,4,8),true,(105421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[165, 12, 24, 191, 8, 7],⟨areaIndex (1,3,8),false,(504659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[166, 13, 25, 192, 166],⟨areaIndex (1,8,9),false,(520923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[167, 14, 26, 193, 43, 184],⟨areaIndex (3,4,8),true,(227309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[138, 8, 190, 191, 212, 42, 209],⟨areaIndex (0,1,7),true,(87489/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 176, 180, 27, 203, 7],⟨areaIndex (0,7,9),true,(162499/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(162499/1000000)⟩, ⟨areaIndex (0,1,7),true,(87489/500000)⟩, ⟨areaIndex (3,4,8),true,(227309/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(520923/1000000)⟩, ⟨areaIndex (1,3,8),false,(504659/1000000)⟩, ⟨areaIndex (0,4,8),true,(105421/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(128671/1000000)⟩, ⟨areaIndex (4,7,8),false,(262231/1000000)⟩, ⟨areaIndex (0,8,9),true,(168587/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(442081/1000000)⟩, ⟨areaIndex (3,5,7),true,(86699/500000)⟩, ⟨areaIndex (0,4,7),false,(241293/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 0,[186, 28],⟨areaIndex (1,3,4),true,(86779/125000)⟩⟩, .regular ⟨.polynomial 27,[31, 178],⟨areaIndex (1,4,9),true,(176929/250000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 210, 199],⟨areaIndex (0,1,3),true,(180489/500000)⟩⟩, .regular ⟨.polynomial 37,[210, 8, 5],⟨areaIndex (0,3,4),true,(42573/100000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 211, 9],⟨areaIndex (3,4,8),false,(221037/500000)⟩⟩, .regular ⟨.polynomial 29,[212, 11, 32],⟨areaIndex (0,3,5),true,(15103/40000)⟩⟩,
   .regular ⟨.polynomial 30,[214, 6, 38],⟨areaIndex (0,3,9),true,(354953/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 208, 186],⟨areaIndex (0,5,7),true,(314671/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 8, 212, 209, 19],⟨areaIndex (0,8,9),true,(169239/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 44, 220, 8, 181],⟨areaIndex (0,1,4),true,(107249/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 207, 218, 208, 26],⟨areaIndex (3,5,7),true,(173521/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 200, 216, 10, 26],⟨areaIndex (1,4,5),true,(931/8000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(931/8000)⟩, ⟨areaIndex (3,5,7),true,(173521/1000000)⟩, ⟨areaIndex (0,1,4),true,(107249/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(169239/1000000)⟩, ⟨areaIndex (0,5,7),true,(314671/1000000)⟩, ⟨areaIndex (0,3,9),true,(354953/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(15103/40000)⟩, ⟨areaIndex (3,4,8),false,(221037/500000)⟩, ⟨areaIndex (0,3,4),true,(42573/100000)⟩,
   ⟨areaIndex (0,1,3),true,(180489/500000)⟩, ⟨areaIndex (1,4,9),true,(176929/250000)⟩, ⟨areaIndex (1,3,4),true,(86779/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 6,[2, 29, 216, 208, 182],⟨areaIndex (0,4,8),true,(52897/500000)⟩⟩, .regular ⟨.polynomial 7,[12, 30, 209, 200, 183],⟨areaIndex (3,4,8),true,(113663/500000)⟩⟩,
   .regular ⟨.polynomial 39,[40, 191, 200, 195, 21],⟨areaIndex (3,7,9),true,(6347/62500)⟩⟩, .regular ⟨.polynomial 10,[219, 192, 6, 196, 33],⟨areaIndex (0,7,9),true,(162621/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[36, 223, 44, 13, 212, 224, 31],⟨areaIndex (1,7,8),true,(54783/500000)⟩⟩, .regular ⟨.polynomial 12,[213, 10, 34, 14, 15, 224, 32],⟨areaIndex (1,8,9),true,(976/3125)⟩⟩,
   .regular ⟨.polynomial 34,[195, 14, 35, 226, 199, 225, 193],⟨areaIndex (4,7,8),true,(47207/500000)⟩⟩, .regular ⟨.polynomial 14,[8, 215, 198, 18, 205, 7, 38],⟨areaIndex (3,5,8),true,(39727/250000)⟩⟩,
   .regular ⟨.polynomial 35,[216, 5, 37, 217, 18, 206, 23],⟨areaIndex (3,4,7),true,(97267/500000)⟩⟩, .regular ⟨.polynomial 41,[20, 198, 217, 6, 42, 202, 16],⟨areaIndex (1,7,9),true,(229231/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[229, 9, 8],⟨areaIndex (0,3,4),true,(10653/25000)⟩⟩, .regular ⟨.polynomial 18,[230, 29, 3],⟨areaIndex (0,3,5),true,(380579/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(380579/1000000)⟩, ⟨areaIndex (0,3,4),true,(10653/25000)⟩, ⟨areaIndex (1,7,9),true,(229231/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(97267/500000)⟩, ⟨areaIndex (3,5,8),true,(39727/250000)⟩, ⟨areaIndex (4,7,8),true,(47207/500000)⟩,
   ⟨areaIndex (1,8,9),true,(976/3125)⟩, ⟨areaIndex (1,7,8),true,(54783/500000)⟩, ⟨areaIndex (0,7,9),true,(162621/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6347/62500)⟩, ⟨areaIndex (3,4,8),true,(113663/500000)⟩, ⟨areaIndex (0,4,8),true,(52897/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 19,[232, 8, 9],⟨areaIndex (0,3,9),true,(357173/1000000)⟩⟩, .regular ⟨.polynomial 20,[222, 8, 211],⟨areaIndex (1,3,8),true,(147783/500000)⟩⟩,
   .regular ⟨.polynomial 42,[222, 9, 7],⟨areaIndex (1,4,7),true,(14849/50000)⟩⟩, .regular ⟨.polynomial 43,[197, 5, 208],⟨areaIndex (1,4,7),false,(286037/500000)⟩⟩,
   .regular ⟨.polynomial 45,[224, 198, 10],⟨areaIndex (4,8,9),false,(97797/200000)⟩⟩, .regular ⟨.polynomial 36,[10, 210, 206],⟨areaIndex (4,8,9),true,(140207/500000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(14347/25000)⟩⟩, .regular ⟨.polynomial 22,[28],⟨areaIndex (0,3,4),false,(319511/500000)⟩⟩,
   .regular ⟨.polynomial 23,[31],⟨areaIndex (0,1,4),false,(38221/125000)⟩⟩, .regular ⟨.polynomial 23,[23],⟨areaIndex (1,3,4),false,(892751/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 3] ⟨areaIndex (1,3,9),true,(78403/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 232, 243, 36, 2, 3],⟨areaIndex (0,4,7),false,(481461/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(481461/1000000)⟩, ⟨areaIndex (1,3,9),true,(78403/500000)⟩, ⟨areaIndex (1,3,4),false,(892751/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(38221/125000)⟩, ⟨areaIndex (0,3,4),false,(319511/500000)⟩, ⟨areaIndex (0,1,3),false,(14347/25000)⟩,
   ⟨areaIndex (4,8,9),true,(140207/500000)⟩, ⟨areaIndex (4,8,9),false,(97797/200000)⟩, ⟨areaIndex (1,4,7),false,(286037/500000)⟩,
   ⟨areaIndex (1,4,7),true,(14849/50000)⟩, ⟨areaIndex (1,3,8),true,(147783/500000)⟩, ⟨areaIndex (0,3,9),true,(357173/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 233, 244, 37, 12, 234],⟨areaIndex (3,5,7),true,(8707/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 23, 24, 244, 5],⟨areaIndex (3,4,8),false,(110057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 19, 239, 25, 242, 22],⟨areaIndex (0,8,9),true,(42447/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[43, 225, 22, 236, 235, 1],⟨areaIndex (4,7,8),false,(260837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 21, 23, 236, 251, 245, 32],⟨areaIndex (0,5,8),true,(32259/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[211, 11, 23, 237, 31, 245],⟨areaIndex (0,4,8),true,(52899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[212, 12, 24, 238, 8, 7],⟨areaIndex (1,3,8),false,(1574/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[213, 13, 25, 239, 213],⟨areaIndex (1,8,9),false,(520891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[214, 14, 26, 240, 43, 231],⟨areaIndex (3,4,8),true,(227351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[185, 8, 237, 238, 259, 42, 256],⟨areaIndex (0,1,7),true,(21929/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 223, 227, 27, 250, 7],⟨areaIndex (0,7,9),true,(164283/1000000)⟩⟩, .regular ⟨.polynomial 0,[233, 28],⟨areaIndex (1,3,4),true,(86783/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(86783/125000)⟩, ⟨areaIndex (0,7,9),true,(164283/1000000)⟩, ⟨areaIndex (0,1,7),true,(21929/125000)⟩,
   ⟨areaIndex (3,4,8),true,(227351/1000000)⟩, ⟨areaIndex (1,8,9),false,(520891/1000000)⟩, ⟨areaIndex (1,3,8),false,(1574/3125)⟩,
   ⟨areaIndex (0,4,8),true,(52899/500000)⟩, ⟨areaIndex (0,5,8),true,(32259/250000)⟩, ⟨areaIndex (4,7,8),false,(260837/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(42447/250000)⟩, ⟨areaIndex (3,4,8),false,(110057/250000)⟩, ⟨areaIndex (3,5,7),true,(8707/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[31, 225],⟨areaIndex (1,4,9),true,(88677/125000)⟩⟩, .regular ⟨.polynomial 28,[3, 257, 246],⟨areaIndex (0,1,3),true,(45179/125000)⟩⟩,
   .regular ⟨.polynomial 37,[257, 8, 5],⟨areaIndex (0,3,4),true,(426149/1000000)⟩⟩, .regular ⟨.polynomial 37,[19, 258, 9],⟨areaIndex (3,4,8),false,(13757/31250)⟩⟩,
   .regular ⟨.polynomial 29,[259, 11, 32],⟨areaIndex (0,3,5),true,(23809/62500)⟩⟩, .regular ⟨.polynomial 30,[261, 6, 38],⟨areaIndex (0,3,9),true,(71767/200000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 255, 233],⟨areaIndex (0,5,7),true,(78759/250000)⟩⟩, .regular ⟨.polynomial 33,[13, 8, 259, 256, 19],⟨areaIndex (0,8,9),true,(85077/500000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 44, 267, 8, 228],⟨areaIndex (0,1,4),true,(53843/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 254, 265, 255, 26],⟨areaIndex (3,5,7),true,(174199/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 247, 263, 10, 26],⟨areaIndex (1,4,5),true,(116711/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 29, 263, 255, 229],⟨areaIndex (0,4,8),true,(21187/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(21187/200000)⟩, ⟨areaIndex (1,4,5),true,(116711/1000000)⟩, ⟨areaIndex (3,5,7),true,(174199/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(53843/500000)⟩, ⟨areaIndex (0,8,9),true,(85077/500000)⟩, ⟨areaIndex (0,5,7),true,(78759/250000)⟩,
   ⟨areaIndex (0,3,9),true,(71767/200000)⟩, ⟨areaIndex (0,3,5),true,(23809/62500)⟩, ⟨areaIndex (3,4,8),false,(13757/31250)⟩,
   ⟨areaIndex (0,3,4),true,(426149/1000000)⟩, ⟨areaIndex (0,1,3),true,(45179/125000)⟩, ⟨areaIndex (1,4,9),true,(88677/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 7,[12, 30, 256, 247, 230],⟨areaIndex (3,4,8),true,(227361/1000000)⟩⟩, .regular ⟨.polynomial 39,[40, 238, 247, 242, 21],⟨areaIndex (3,7,9),true,(51259/500000)⟩⟩,
   .regular ⟨.polynomial 10,[266, 239, 6, 243, 33],⟨areaIndex (0,7,9),true,(164353/1000000)⟩⟩, .regular ⟨.polynomial 40,[36, 270, 44, 13, 259, 271, 31],⟨areaIndex (1,7,8),true,(27539/250000)⟩⟩,
   .regular ⟨.polynomial 12,[260, 10, 34, 14, 15, 271, 32],⟨areaIndex (1,8,9),true,(31407/100000)⟩⟩, .regular ⟨.polynomial 34,[242, 14, 35, 273, 246, 272, 240],⟨areaIndex (4,7,8),true,(23617/250000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 262, 245, 18, 252, 7, 38],⟨areaIndex (3,5,8),true,(40039/250000)⟩⟩, .regular ⟨.polynomial 35,[263, 5, 37, 264, 18, 253, 23],⟨areaIndex (3,4,7),true,(48757/250000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 245, 264, 6, 42, 249, 16],⟨areaIndex (1,7,9),true,(46153/200000)⟩⟩, .regular ⟨.polynomial 17,[276, 9, 8],⟨areaIndex (0,3,4),true,(53287/125000)⟩⟩,
   .regular ⟨.polynomial 18,[277, 29, 3],⟨areaIndex (0,3,5),true,(23887/62500)⟩⟩, .regular ⟨.polynomial 19,[279, 8, 9],⟨areaIndex (0,3,9),true,(359871/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(359871/1000000)⟩, ⟨areaIndex (0,3,5),true,(23887/62500)⟩, ⟨areaIndex (0,3,4),true,(53287/125000)⟩,
   ⟨areaIndex (1,7,9),true,(46153/200000)⟩, ⟨areaIndex (3,4,7),true,(48757/250000)⟩, ⟨areaIndex (3,5,8),true,(40039/250000)⟩,
   ⟨areaIndex (4,7,8),true,(23617/250000)⟩, ⟨areaIndex (1,8,9),true,(31407/100000)⟩, ⟨areaIndex (1,7,8),true,(27539/250000)⟩,
   ⟨areaIndex (0,7,9),true,(164353/1000000)⟩, ⟨areaIndex (3,7,9),true,(51259/500000)⟩, ⟨areaIndex (3,4,8),true,(227361/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 20,[269, 8, 258],⟨areaIndex (1,3,8),true,(74039/250000)⟩⟩, .regular ⟨.polynomial 42,[269, 9, 7],⟨areaIndex (1,4,7),true,(37203/125000)⟩⟩,
   .regular ⟨.polynomial 43,[244, 5, 255],⟨areaIndex (1,4,7),false,(28527/50000)⟩⟩, .regular ⟨.polynomial 45,[271, 245, 10],⟨areaIndex (4,8,9),false,(97447/200000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 257, 253],⟨areaIndex (4,8,9),true,(70117/250000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(71713/125000)⟩⟩,
   .regular ⟨.polynomial 22,[28],⟨areaIndex (0,3,4),false,(79821/125000)⟩⟩, .regular ⟨.polynomial 23,[31],⟨areaIndex (0,1,4),false,(38217/125000)⟩⟩,
   .regular ⟨.polynomial 23,[23],⟨areaIndex (1,3,4),false,(446157/500000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 3] ⟨areaIndex (1,3,9),true,(158053/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 279, 290, 36, 2, 3],⟨areaIndex (0,4,7),false,(4811/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 280, 291, 37, 12, 281],⟨areaIndex (3,5,7),true,(34891/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(34891/200000)⟩, ⟨areaIndex (0,4,7),false,(4811/10000)⟩, ⟨areaIndex (1,3,9),true,(158053/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(446157/500000)⟩, ⟨areaIndex (0,1,4),false,(38217/125000)⟩, ⟨areaIndex (0,3,4),false,(79821/125000)⟩,
   ⟨areaIndex (0,1,3),false,(71713/125000)⟩, ⟨areaIndex (4,8,9),true,(70117/250000)⟩, ⟨areaIndex (4,8,9),false,(97447/200000)⟩,
   ⟨areaIndex (1,4,7),false,(28527/50000)⟩, ⟨areaIndex (1,4,7),true,(37203/125000)⟩, ⟨areaIndex (1,3,8),true,(74039/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 23, 24, 291, 5],⟨areaIndex (3,4,8),false,(439633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 19, 286, 25, 289, 22],⟨areaIndex (0,8,9),true,(21293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[43, 272, 22, 283, 282, 1],⟨areaIndex (4,7,8),false,(260113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 21, 23, 283, 298, 292, 32],⟨areaIndex (0,5,8),true,(16149/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[258, 11, 23, 284, 31, 292],⟨areaIndex (0,4,8),true,(52971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[259, 12, 24, 285, 8, 7],⟨areaIndex (1,3,8),false,(251621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[260, 13, 25, 286, 260],⟨areaIndex (1,8,9),false,(520837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[261, 14, 26, 287, 43, 278],⟨areaIndex (3,4,8),true,(227403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[232, 8, 284, 285, 306, 42, 303],⟨areaIndex (0,1,7),true,(175571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 270, 274, 27, 297, 7],⟨areaIndex (0,7,9),true,(164979/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[280, 28],⟨areaIndex (1,3,4),true,(347159/500000)⟩⟩, .regular ⟨.polynomial 27,[31, 272],⟨areaIndex (1,4,9),true,(355003/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(355003/500000)⟩, ⟨areaIndex (1,3,4),true,(347159/500000)⟩, ⟨areaIndex (0,7,9),true,(164979/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(175571/1000000)⟩, ⟨areaIndex (3,4,8),true,(227403/1000000)⟩, ⟨areaIndex (1,8,9),false,(520837/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(251621/500000)⟩, ⟨areaIndex (0,4,8),true,(52971/500000)⟩, ⟨areaIndex (0,5,8),true,(16149/125000)⟩,
   ⟨areaIndex (4,7,8),false,(260113/1000000)⟩, ⟨areaIndex (0,8,9),true,(21293/125000)⟩, ⟨areaIndex (3,4,8),false,(439633/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[3, 304, 293],⟨areaIndex (0,1,3),true,(361571/1000000)⟩⟩, .regular ⟨.polynomial 37,[304, 8, 5],⟨areaIndex (0,3,4),true,(85269/200000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 305, 9],⟨areaIndex (3,4,8),false,(219813/500000)⟩⟩, .regular ⟨.polynomial 29,[306, 11, 32],⟨areaIndex (0,3,5),true,(95587/250000)⟩⟩,
   .regular ⟨.polynomial 30,[308, 6, 38],⟨areaIndex (0,3,9),true,(360497/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 302, 280],⟨areaIndex (0,5,7),true,(39399/125000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 8, 306, 303, 19],⟨areaIndex (0,8,9),true,(42621/250000)⟩⟩, .regular ⟨.polynomial 44,[6, 44, 314, 8, 275],⟨areaIndex (0,1,4),true,(10783/100000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 301, 312, 302, 26],⟨areaIndex (3,5,7),true,(2181/12500)⟩⟩, .regular ⟨.polynomial 38,[1, 294, 310, 10, 26],⟨areaIndex (1,4,5),true,(116823/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 29, 310, 302, 276],⟨areaIndex (0,4,8),true,(105987/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 30, 303, 294, 277],⟨areaIndex (3,4,8),true,(11371/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(11371/50000)⟩, ⟨areaIndex (0,4,8),true,(105987/1000000)⟩, ⟨areaIndex (1,4,5),true,(116823/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(2181/12500)⟩, ⟨areaIndex (0,1,4),true,(10783/100000)⟩, ⟨areaIndex (0,8,9),true,(42621/250000)⟩,
   ⟨areaIndex (0,5,7),true,(39399/125000)⟩, ⟨areaIndex (0,3,9),true,(360497/1000000)⟩, ⟨areaIndex (0,3,5),true,(95587/250000)⟩,
   ⟨areaIndex (3,4,8),false,(219813/500000)⟩, ⟨areaIndex (0,3,4),true,(85269/200000)⟩, ⟨areaIndex (0,1,3),true,(361571/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 39,[40, 285, 294, 289, 21],⟨areaIndex (3,7,9),true,(5149/50000)⟩⟩, .regular ⟨.polynomial 10,[313, 286, 6, 290, 33],⟨areaIndex (0,7,9),true,(82503/500000)⟩⟩,
   .regular ⟨.polynomial 40,[36, 317, 44, 13, 306, 318, 31],⟨areaIndex (1,7,8),true,(110379/1000000)⟩⟩, .regular ⟨.polynomial 12,[307, 10, 34, 14, 15, 318, 32],⟨areaIndex (1,8,9),true,(314713/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[289, 14, 35, 320, 293, 319, 287],⟨areaIndex (4,7,8),true,(94497/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 309, 292, 18, 299, 7, 38],⟨areaIndex (3,5,8),true,(160659/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[310, 5, 37, 311, 18, 300, 23],⟨areaIndex (3,4,7),true,(39049/200000)⟩⟩, .regular ⟨.polynomial 41,[20, 292, 311, 6, 42, 296, 16],⟨areaIndex (1,7,9),true,(231313/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[323, 9, 8],⟨areaIndex (0,3,4),true,(426407/1000000)⟩⟩, .regular ⟨.polynomial 18,[324, 29, 3],⟨areaIndex (0,3,5),true,(382851/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[326, 8, 9],⟨areaIndex (0,3,9),true,(180493/500000)⟩⟩, .regular ⟨.polynomial 42,[315, 8, 6],⟨areaIndex (1,4,7),true,(74469/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(74469/250000)⟩, ⟨areaIndex (0,3,9),true,(180493/500000)⟩, ⟨areaIndex (0,3,5),true,(382851/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(426407/1000000)⟩, ⟨areaIndex (1,7,9),true,(231313/1000000)⟩, ⟨areaIndex (3,4,7),true,(39049/200000)⟩,
   ⟨areaIndex (3,5,8),true,(160659/1000000)⟩, ⟨areaIndex (4,7,8),true,(94497/1000000)⟩, ⟨areaIndex (1,8,9),true,(314713/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(110379/1000000)⟩, ⟨areaIndex (0,7,9),true,(82503/500000)⟩, ⟨areaIndex (3,7,9),true,(5149/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[290, 4, 301],⟨areaIndex (1,4,7),false,(71249/125000)⟩⟩, .regular ⟨.polynomial 45,[317, 291, 9],⟨areaIndex (4,8,9),false,(7603/15625)⟩⟩,
   .regular ⟨.polynomial 36,[9, 303, 299],⟨areaIndex (4,8,9),true,(280497/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (0,1,3),false,(573593/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[27],⟨areaIndex (0,3,4),false,(638429/1000000)⟩⟩, .regular ⟨.polynomial 23,[30],⟨areaIndex (0,1,4),false,(152841/500000)⟩⟩,
   .regular ⟨.polynomial 23,[22],⟨areaIndex (1,3,4),false,(89217/100000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 3] ⟨areaIndex (1,3,9),true,(79291/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 325, 336, 35, 2, 3],⟨areaIndex (0,4,7),false,(480967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 326, 337, 36, 11, 327],⟨areaIndex (3,5,7),true,(43649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 22, 23, 337, 5],⟨areaIndex (3,4,8),false,(219721/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 18, 332, 24, 335, 21],⟨areaIndex (0,8,9),true,(170553/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(170553/1000000)⟩, ⟨areaIndex (3,4,8),false,(219721/500000)⟩, ⟨areaIndex (3,5,7),true,(43649/250000)⟩,
   ⟨areaIndex (0,4,7),false,(480967/1000000)⟩, ⟨areaIndex (1,3,9),true,(79291/500000)⟩, ⟨areaIndex (1,3,4),false,(89217/100000)⟩,
   ⟨areaIndex (0,1,4),false,(152841/500000)⟩, ⟨areaIndex (0,3,4),false,(638429/1000000)⟩, ⟨areaIndex (0,1,3),false,(573593/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(280497/1000000)⟩, ⟨areaIndex (4,8,9),false,(7603/15625)⟩, ⟨areaIndex (1,4,7),false,(71249/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[42, 318, 21, 329, 328, 1],⟨areaIndex (4,7,8),false,(259837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 20, 22, 329, 344, 338, 31],⟨areaIndex (0,5,8),true,(32313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[304, 11, 22, 330, 30, 338],⟨areaIndex (0,4,8),true,(10599/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[305, 12, 23, 331, 8, 7],⟨areaIndex (1,3,8),false,(251537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[306, 13, 24, 332, 306],⟨areaIndex (1,8,9),false,(65101/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[307, 14, 25, 333, 42, 324],⟨areaIndex (3,4,8),true,(113721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[278, 8, 330, 331, 352, 41, 349],⟨areaIndex (0,1,7),true,(87807/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 316, 320, 26, 343, 7],⟨areaIndex (0,7,9),true,(165237/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[326, 27],⟨areaIndex (1,3,4),true,(694347/1000000)⟩⟩, .regular ⟨.polynomial 27,[30, 318],⟨areaIndex (1,4,9),true,(710229/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 350, 339],⟨areaIndex (0,1,3),true,(180807/500000)⟩⟩, .regular ⟨.polynomial 37,[350, 8, 5],⟨areaIndex (0,3,4),true,(6663/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(6663/15625)⟩, ⟨areaIndex (0,1,3),true,(180807/500000)⟩, ⟨areaIndex (1,4,9),true,(710229/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(694347/1000000)⟩, ⟨areaIndex (0,7,9),true,(165237/1000000)⟩, ⟨areaIndex (0,1,7),true,(87807/500000)⟩,
   ⟨areaIndex (3,4,8),true,(113721/500000)⟩, ⟨areaIndex (1,8,9),false,(65101/125000)⟩, ⟨areaIndex (1,3,8),false,(251537/500000)⟩,
   ⟨areaIndex (0,4,8),true,(10599/100000)⟩, ⟨areaIndex (0,5,8),true,(32313/250000)⟩, ⟨areaIndex (4,7,8),false,(259837/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 29,[351, 10, 30],⟨areaIndex (0,3,5),true,(382911/1000000)⟩⟩, .regular ⟨.polynomial 30,[353, 5, 36],⟨areaIndex (0,3,9),true,(361217/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 6, 350, 347, 17],⟨areaIndex (0,8,9),true,(34121/200000)⟩⟩, .regular ⟨.polynomial 44,[4, 41, 358, 6, 319],⟨areaIndex (0,1,4),true,(107879/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 345, 356, 346, 24],⟨areaIndex (3,5,7),true,(34921/200000)⟩⟩, .regular ⟨.polynomial 38,[1, 338, 354, 8, 24],⟨areaIndex (1,4,5),true,(5843/50000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 27, 354, 346, 320],⟨areaIndex (0,4,8),true,(53003/500000)⟩⟩, .regular ⟨.polynomial 7,[10, 28, 347, 338, 321],⟨areaIndex (3,4,8),true,(227451/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[37, 329, 338, 333, 19],⟨areaIndex (3,7,9),true,(103167/1000000)⟩⟩, .regular ⟨.polynomial 10,[357, 330, 6, 334, 31],⟨areaIndex (0,7,9),true,(165247/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 361, 41, 11, 350, 362, 29],⟨areaIndex (1,7,8),true,(110463/1000000)⟩⟩, .regular ⟨.polynomial 12,[351, 9, 32, 12, 13, 362, 30],⟨areaIndex (1,8,9),true,(157477/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(157477/500000)⟩, ⟨areaIndex (1,7,8),true,(110463/1000000)⟩, ⟨areaIndex (0,7,9),true,(165247/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(103167/1000000)⟩, ⟨areaIndex (3,4,8),true,(227451/1000000)⟩, ⟨areaIndex (0,4,8),true,(53003/500000)⟩,
   ⟨areaIndex (1,4,5),true,(5843/50000)⟩, ⟨areaIndex (3,5,7),true,(34921/200000)⟩, ⟨areaIndex (0,1,4),true,(107879/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(34121/200000)⟩, ⟨areaIndex (0,3,9),true,(361217/1000000)⟩, ⟨areaIndex (0,3,5),true,(382911/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 34,[333, 12, 33, 364, 337, 363, 331],⟨areaIndex (4,7,8),true,(94511/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 353, 336, 16, 343, 7, 36],⟨areaIndex (3,5,8),true,(32169/200000)⟩⟩,
   .regular ⟨.polynomial 35,[354, 5, 35, 355, 16, 344, 21],⟨areaIndex (3,4,7),true,(39067/200000)⟩⟩, .regular ⟨.polynomial 17,[366, 8, 7],⟨areaIndex (0,3,4),true,(426457/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[367, 26, 2],⟨areaIndex (0,3,5),true,(383097/1000000)⟩⟩, .regular ⟨.polynomial 19,[369, 7, 8],⟨areaIndex (0,3,9),true,(180707/500000)⟩⟩,
   .regular ⟨.polynomial 42,[358, 7, 5],⟨areaIndex (1,4,7),true,(148987/500000)⟩⟩, .regular ⟨.polynomial 45,[359, 333, 7],⟨areaIndex (4,8,9),false,(486351/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 345, 341],⟨areaIndex (4,8,9),true,(280511/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (0,1,3),false,(573543/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[23],⟨areaIndex (0,3,4),false,(319193/500000)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (0,1,4),false,(305653/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(305653/1000000)⟩, ⟨areaIndex (0,3,4),false,(319193/500000)⟩, ⟨areaIndex (0,1,3),false,(573543/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(280511/1000000)⟩, ⟨areaIndex (4,8,9),false,(486351/1000000)⟩, ⟨areaIndex (1,4,7),true,(148987/500000)⟩,
   ⟨areaIndex (0,3,9),true,(180707/500000)⟩, ⟨areaIndex (0,3,5),true,(383097/1000000)⟩, ⟨areaIndex (0,3,4),true,(426457/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(39067/200000)⟩, ⟨areaIndex (3,5,8),true,(32169/200000)⟩, ⟨areaIndex (4,7,8),true,(94511/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 23,[20],⟨areaIndex (1,3,4),false,(892121/1000000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [7, 3] ⟨areaIndex (1,3,9),true,(158787/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 367, 378, 31, 2, 3],⟨areaIndex (0,4,7),false,(12023/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 368, 379, 32, 10, 369],⟨areaIndex (3,5,7),true,(174651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 20, 21, 379, 5],⟨areaIndex (3,4,8),false,(21969/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 16, 374, 22, 377, 19],⟨areaIndex (0,8,9),true,(170629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[38, 360, 19, 371, 370, 1],⟨areaIndex (4,7,8),false,(129869/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[345, 10, 19, 371, 27, 379],⟨areaIndex (0,4,8),true,(106007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[346, 11, 20, 372, 7, 6],⟨areaIndex (1,3,8),false,(50301/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[347, 12, 21, 373, 347],⟨areaIndex (1,8,9),false,(260397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[348, 13, 22, 374, 37, 365],⟨areaIndex (3,4,8),true,(113731/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[319, 7, 371, 372, 393, 36, 390],⟨areaIndex (0,1,7),true,(175627/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(175627/1000000)⟩, ⟨areaIndex (3,4,8),true,(113731/500000)⟩, ⟨areaIndex (1,8,9),false,(260397/500000)⟩,
   ⟨areaIndex (1,3,8),false,(50301/100000)⟩, ⟨areaIndex (0,4,8),true,(106007/1000000)⟩, ⟨areaIndex (4,7,8),false,(129869/500000)⟩,
   ⟨areaIndex (0,8,9),true,(170629/1000000)⟩, ⟨areaIndex (3,4,8),false,(21969/50000)⟩, ⟨areaIndex (3,5,7),true,(174651/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(12023/25000)⟩, ⟨areaIndex (1,3,9),true,(158787/1000000)⟩, ⟨areaIndex (1,3,4),false,(892121/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[16, 357, 361, 23, 384, 6],⟨areaIndex (0,7,9),true,(82667/500000)⟩⟩, .regular ⟨.polynomial 0,[367, 24],⟨areaIndex (1,3,4),true,(694361/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 359],⟨areaIndex (1,4,9),true,(710313/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 391, 380],⟨areaIndex (0,1,3),true,(361627/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[391, 8, 5],⟨areaIndex (0,3,4),true,(426469/1000000)⟩⟩, .regular ⟨.polynomial 30,[393, 4, 32],⟨areaIndex (0,3,9),true,(361501/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 5, 390, 387, 15],⟨areaIndex (0,8,9),true,(170649/1000000)⟩⟩, .regular ⟨.polynomial 44,[3, 37, 398, 5, 359],⟨areaIndex (0,1,4),true,(21579/200000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 23, 392, 384, 358],⟨areaIndex (0,4,8),true,(26503/250000)⟩⟩, .regular ⟨.polynomial 7,[7, 24, 385, 376, 359],⟨areaIndex (3,4,8),true,(227467/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 367, 376, 371, 15],⟨areaIndex (3,7,9),true,(103239/1000000)⟩⟩, .regular ⟨.polynomial 10,[395, 368, 4, 372, 27],⟨areaIndex (0,7,9),true,(82669/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(82669/500000)⟩, ⟨areaIndex (3,7,9),true,(103239/1000000)⟩, ⟨areaIndex (3,4,8),true,(227467/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(26503/250000)⟩, ⟨areaIndex (0,1,4),true,(21579/200000)⟩, ⟨areaIndex (0,8,9),true,(170649/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(361501/1000000)⟩, ⟨areaIndex (0,3,4),true,(426469/1000000)⟩, ⟨areaIndex (0,1,3),true,(361627/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(710313/1000000)⟩, ⟨areaIndex (1,3,4),true,(694361/1000000)⟩, ⟨areaIndex (0,7,9),true,(82667/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[29, 399, 35, 8, 388, 400, 25],⟨areaIndex (1,7,8),true,(55247/500000)⟩⟩, .regular ⟨.polynomial 12,[389, 7, 28, 9, 10, 400, 26],⟨areaIndex (1,8,9),true,(315043/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[371, 9, 29, 402, 375, 401, 369],⟨areaIndex (4,7,8),true,(94517/1000000)⟩⟩, .regular ⟨.polynomial 35,[391, 4, 30, 392, 12, 381, 17],⟨areaIndex (3,4,7),true,(19537/100000)⟩⟩,
   .regular ⟨.polynomial 17,[403, 7, 6],⟨areaIndex (0,3,4),true,(426479/1000000)⟩⟩, .regular ⟨.polynomial 45,[393, 367, 3],⟨areaIndex (4,8,9),false,(243131/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 379, 375],⟨areaIndex (4,8,9),true,(280517/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (0,1,3),false,(573521/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16],⟨areaIndex (0,3,4),false,(638373/1000000)⟩⟩, .regular ⟨.polynomial 23,[19],⟨areaIndex (0,1,4),false,(305639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 399, 410, 22, 0, 1],⟨areaIndex (0,4,7),false,(240451/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[2, 13, 14, 410, 2],⟨areaIndex (3,4,8),false,(439361/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(439361/1000000)⟩, ⟨areaIndex (0,4,7),false,(240451/500000)⟩, ⟨areaIndex (0,1,4),false,(305639/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(638373/1000000)⟩, ⟨areaIndex (0,1,3),false,(573521/1000000)⟩, ⟨areaIndex (4,8,9),true,(280517/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(243131/500000)⟩, ⟨areaIndex (0,3,4),true,(426479/1000000)⟩, ⟨areaIndex (3,4,7),true,(19537/100000)⟩,
   ⟨areaIndex (4,7,8),true,(94517/1000000)⟩, ⟨areaIndex (1,8,9),true,(315043/1000000)⟩, ⟨areaIndex (1,7,8),true,(55247/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[1, 9, 405, 15, 408, 12],⟨areaIndex (0,8,9),true,(85329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[28, 391, 12, 402, 401, 1],⟨areaIndex (4,7,8),false,(259703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[376, 7, 12, 402, 18, 410],⟨areaIndex (0,4,8),true,(106013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[9, 384, 388, 12, 411, 2],⟨areaIndex (0,7,9),true,(16537/100000)⟩⟩,
   .regular ⟨.polynomial 0,[394, 13],⟨areaIndex (1,3,4),true,(694367/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 1, 413, 410, 6],⟨areaIndex (0,8,9),true,(34133/200000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 387, 396, 391, 4],⟨areaIndex (3,7,9),true,(20653/200000)⟩⟩, .regular ⟨.polynomial 10,[415, 388, 1, 392, 13],⟨areaIndex (0,7,9),true,(165371/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[420, 0, 1],⟨areaIndex (0,3,9),true,(90409/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(90409/250000)⟩, ⟨areaIndex (0,7,9),true,(165371/1000000)⟩, ⟨areaIndex (3,7,9),true,(20653/200000)⟩,
   ⟨areaIndex (0,8,9),true,(34133/200000)⟩, ⟨areaIndex (1,3,4),true,(694367/1000000)⟩, ⟨areaIndex (0,7,9),true,(16537/100000)⟩,
   ⟨areaIndex (0,4,8),true,(106013/1000000)⟩, ⟨areaIndex (4,7,8),false,(259703/1000000)⟩, ⟨areaIndex (0,8,9),true,(85329/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(90409/250000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(694367/1000000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmpmStage0
