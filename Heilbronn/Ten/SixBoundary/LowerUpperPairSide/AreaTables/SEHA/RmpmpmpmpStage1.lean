module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(523683/1000000)), ((21139/200000),(510329/1000000)), ((222839/500000),(881577/1000000)), ((231271/500000),(907/1000)), ((21139/200000),(107591/200000)), ((12577/25000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((829/2000),(86881/100000)), ((60071/200000),(187353/250000)), ((39739/200000),(63251/100000)), ((148181/500000),(820587/1000000)), ((816039/1000000),(1)), ((119863/1000000),(136341/250000))]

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
  [⟨areaIndex (4,8,9),false,(62370769833/100000000000)⟩, ⟨areaIndex (2,3,5),false,(479275973/500000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(719300781293/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(97812882657/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (62370769833/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (719300781293/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation5 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 1 2 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 3 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 1 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,1,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (0,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 3 1 4 8 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 3 4 7 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 7 1 4 8 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,7,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 3 1 4 7 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 1 3 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,4,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,4,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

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
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 14],⟨areaIndex (4,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 27, 17],⟨areaIndex (1,4,7),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 26, 12],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[45, 30, 42, 32, 10],⟨areaIndex (1,2,5),true,(12719/125000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 30, 40, 31, 11],⟨areaIndex (3,5,7),true,(125801/1000000)⟩⟩, .regular ⟨.polynomial 5,[45, 15, 38, 29, 7],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 16, 30, 21, 8],⟨areaIndex (3,4,8),true,(226181/1000000)⟩⟩, .regular ⟨.polynomial 7,[46, 29, 44, 3, 10],⟨areaIndex (0,2,5),true,(93853/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 16, 38, 18, 7],⟨areaIndex (0,8,9),true,(121327/1000000)⟩⟩, .regular ⟨.polynomial 9,[42, 17, 0, 20, 9],⟨areaIndex (0,7,9),true,(30393/250000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 52, 30, 51, 31, 49, 11],⟨areaIndex (0,1,7),true,(20487/200000)⟩⟩, .regular ⟨.polynomial 11,[6, 35, 20, 39, 25, 36, 9],⟨areaIndex (3,5,8),true,(121517/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(121517/1000000)⟩, ⟨areaIndex (0,1,7),true,(20487/200000)⟩, ⟨areaIndex (0,7,9),true,(30393/250000)⟩,
   ⟨areaIndex (0,8,9),true,(121327/1000000)⟩, ⟨areaIndex (0,2,5),true,(93853/1000000)⟩, ⟨areaIndex (3,4,8),true,(226181/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (3,5,7),true,(125801/1000000)⟩, ⟨areaIndex (1,2,5),true,(12719/125000)⟩,
   ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,4,7),false,(141661/200000)⟩, ⟨areaIndex (4,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 20, 35, 42, 50, 24, 17],⟨areaIndex (1,7,8),true,(18967/200000)⟩⟩, .regular ⟨.polynomial 13,[2, 49, 39],⟨areaIndex (0,1,3),true,(57687/200000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 8, 7],⟨areaIndex (0,3,4),true,(16973/40000)⟩⟩, .regular ⟨.polynomial 15,[50, 46, 3],⟨areaIndex (0,3,5),true,(307517/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 6, 29],⟨areaIndex (0,3,9),true,(76893/250000)⟩⟩, .regular ⟨.polynomial 17,[43, 4, 31],⟨areaIndex (1,3,8),true,(56167/200000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (0,1,3),false,(23027/40000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (0,3,4),false,(142313/200000)⟩⟩,
   .regular ⟨.polynomial 19,[48],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .support 20 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [4, 2] ⟨areaIndex (1,3,9),true,(134491/1000000)⟩,
   .regular ⟨.polynomial 21,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 49, 59, 12, 2, 3],⟨areaIndex (0,4,7),false,(265547/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(265547/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(134491/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(142313/200000)⟩, ⟨areaIndex (0,1,3),false,(23027/40000)⟩,
   ⟨areaIndex (1,3,8),true,(56167/200000)⟩, ⟨areaIndex (0,3,9),true,(76893/250000)⟩, ⟨areaIndex (0,3,5),true,(307517/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(16973/40000)⟩, ⟨areaIndex (0,1,3),true,(57687/200000)⟩, ⟨areaIndex (1,7,8),true,(18967/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[5, 50, 60, 13, 64, 28],⟨areaIndex (1,4,7),false,(294141/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 51, 61, 14, 17, 21, 2],⟨areaIndex (2,5,7),false,(11647/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 52, 62, 15, 10, 53],⟨areaIndex (3,5,7),true,(80897/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 39, 57, 21, 60, 17],⟨areaIndex (0,8,9),true,(72797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, false⟩,[32, 21, 52, 10, 6, 51],⟨areaIndex (1,8,9),true,(231919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[33, 22, 53, 11, 31, 44],⟨areaIndex (4,8,9),false,(510799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 42, 17, 54, 69, 64, 62],⟨areaIndex (0,5,8),true,(30601/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[33, 41, 2, 55, 35, 9],⟨areaIndex (1,3,8),false,(3177/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 5, 52, 53, 74, 18, 71],⟨areaIndex (0,1,7),true,(153117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 42, 51, 52, 55, 6],⟨areaIndex (3,5,8),true,(34167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[4, 42, 45, 46, 67, 6],⟨areaIndex (0,7,9),true,(76431/500000)⟩⟩, .regular ⟨.polynomial 22,[22, 43],⟨areaIndex (1,4,9),true,(138937/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(138937/200000)⟩, ⟨areaIndex (0,7,9),true,(76431/500000)⟩, ⟨areaIndex (3,5,8),true,(34167/250000)⟩,
   ⟨areaIndex (0,1,7),true,(153117/1000000)⟩, ⟨areaIndex (1,3,8),false,(3177/6250)⟩, ⟨areaIndex (0,5,8),true,(30601/250000)⟩,
   ⟨areaIndex (4,8,9),false,(510799/1000000)⟩, ⟨areaIndex (1,8,9),true,(231919/1000000)⟩, ⟨areaIndex (0,8,9),true,(72797/500000)⟩,
   ⟨areaIndex (3,5,7),true,(80897/500000)⟩, ⟨areaIndex (2,5,7),false,(11647/20000)⟩, ⟨areaIndex (1,4,7),false,(294141/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[3, 72, 62],⟨areaIndex (0,1,3),true,(339117/1000000)⟩⟩, .regular ⟨.polynomial 24,[72, 6, 3],⟨areaIndex (0,3,5),true,(44009/125000)⟩⟩,
   .regular ⟨.polynomial 25,[74, 3, 51],⟨areaIndex (0,3,9),true,(169431/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 69, 48],⟨areaIndex (0,5,7),true,(77101/250000)⟩⟩,
   .regular ⟨.polynomial 27,[34, 5, 73, 70, 16],⟨areaIndex (0,8,9),true,(151789/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 67, 77, 68, 22],⟨areaIndex (3,5,7),true,(5281/31250)⟩⟩,
   .regular ⟨.polynomial 9,[75, 50, 1, 53, 12],⟨areaIndex (0,7,9),true,(15399/100000)⟩⟩, .regular ⟨.polynomial 28,[67, 4, 53, 6, 7, 78, 23],⟨areaIndex (1,8,9),true,(268047/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[52, 29, 54, 80, 55, 79, 50],⟨areaIndex (4,7,8),true,(18817/200000)⟩⟩, .regular ⟨.polynomial 11,[3, 69, 54, 73, 59, 70, 20],⟨areaIndex (3,5,8),true,(153137/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[70, 59, 56, 72, 10, 60, 43],⟨areaIndex (3,4,7),true,(18993/100000)⟩⟩, .regular ⟨.polynomial 12,[87, 55, 11, 77, 85, 2, 52],⟨areaIndex (1,7,8),true,(23757/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(23757/250000)⟩, ⟨areaIndex (3,4,7),true,(18993/100000)⟩, ⟨areaIndex (3,5,8),true,(153137/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(18817/200000)⟩, ⟨areaIndex (1,8,9),true,(268047/1000000)⟩, ⟨areaIndex (0,7,9),true,(15399/100000)⟩,
   ⟨areaIndex (3,5,7),true,(5281/31250)⟩, ⟨areaIndex (0,8,9),true,(151789/1000000)⟩, ⟨areaIndex (0,5,7),true,(77101/250000)⟩,
   ⟨areaIndex (0,3,9),true,(169431/500000)⟩, ⟨areaIndex (0,3,5),true,(44009/125000)⟩, ⟨areaIndex (0,1,3),true,(339117/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 15,[83, 17, 2],⟨areaIndex (0,3,5),true,(368541/1000000)⟩⟩, .regular ⟨.polynomial 16,[85, 6, 62],⟨areaIndex (0,3,9),true,(33999/100000)⟩⟩,
   .regular ⟨.polynomial 17,[76, 2, 64],⟨areaIndex (1,3,8),true,(70257/250000)⟩⟩, .regular ⟨.polynomial 31,[75, 3, 6],⟨areaIndex (1,4,7),true,(282113/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 63, 60],⟨areaIndex (4,8,9),true,(56017/200000)⟩⟩, .regular ⟨.polynomial 18,[16],⟨areaIndex (0,3,4),false,(660883/1000000)⟩⟩,
   .support 20 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [4, 35] ⟨areaIndex (1,3,9),true,(74333/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[36, 81, 91, 22, 34, 1],⟨areaIndex (0,4,7),false,(496787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[37, 82, 92, 23, 7, 83],⟨areaIndex (3,5,7),true,(42913/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[3, 50, 51, 92, 3],⟨areaIndex (3,4,8),false,(462739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 13, 88, 52, 91, 15],⟨areaIndex (0,8,9),true,(16251/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[63, 52, 83, 8, 61, 74],⟨areaIndex (4,8,9),false,(255303/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(255303/500000)⟩, ⟨areaIndex (0,8,9),true,(16251/100000)⟩, ⟨areaIndex (3,4,8),false,(462739/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(42913/250000)⟩, ⟨areaIndex (0,4,7),false,(496787/1000000)⟩, ⟨areaIndex (1,3,9),true,(74333/500000)⟩,
   ⟨areaIndex (0,3,4),false,(660883/1000000)⟩, ⟨areaIndex (4,8,9),true,(56017/200000)⟩, ⟨areaIndex (1,4,7),true,(282113/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(70257/250000)⟩, ⟨areaIndex (0,3,9),true,(33999/100000)⟩, ⟨areaIndex (0,3,5),true,(368541/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[28, 74, 12, 86, 84, 2],⟨areaIndex (4,7,8),false,(276403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[36, 16, 13, 85, 100, 95, 21],⟨areaIndex (0,5,8),true,(31763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[64, 9, 18, 86, 102, 95],⟨areaIndex (0,4,8),true,(13159/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[65, 10, 19, 87, 67, 8],⟨areaIndex (1,3,8),false,(505761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[66, 11, 20, 88, 66],⟨areaIndex (1,8,9),false,(26061/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[67, 12, 21, 89, 93, 80],⟨areaIndex (3,4,8),true,(227023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[43, 9, 86, 87, 108, 29, 105],⟨areaIndex (0,1,7),true,(168707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[7, 75, 78, 22, 100, 8],⟨areaIndex (0,7,9),true,(156001/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[20, 76],⟨areaIndex (1,4,9),true,(347439/500000)⟩⟩, .regular ⟨.polynomial 23,[2, 105, 95],⟨areaIndex (0,1,3),true,(354707/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[105, 7, 4],⟨areaIndex (0,3,4),true,(85059/200000)⟩⟩, .regular ⟨.polynomial 33,[17, 106, 8],⟨areaIndex (3,4,8),false,(462611/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(462611/1000000)⟩, ⟨areaIndex (0,3,4),true,(85059/200000)⟩, ⟨areaIndex (0,1,3),true,(354707/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(347439/500000)⟩, ⟨areaIndex (0,7,9),true,(156001/1000000)⟩, ⟨areaIndex (0,1,7),true,(168707/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(227023/1000000)⟩, ⟨areaIndex (1,8,9),false,(26061/50000)⟩, ⟨areaIndex (1,3,8),false,(505761/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(13159/125000)⟩, ⟨areaIndex (0,5,8),true,(31763/250000)⟩, ⟨areaIndex (4,7,8),false,(276403/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[107, 10, 26],⟨areaIndex (0,3,5),true,(373189/1000000)⟩⟩, .regular ⟨.polynomial 25,[109, 5, 86],⟨areaIndex (0,3,9),true,(342001/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 104, 83],⟨areaIndex (0,5,7),true,(78263/250000)⟩⟩, .regular ⟨.polynomial 27,[12, 7, 108, 105, 19],⟨areaIndex (0,8,9),true,(5093/31250)⟩⟩,
   .regular ⟨.polynomial 4,[3, 102, 112, 103, 57],⟨areaIndex (3,5,7),true,(172403/1000000)⟩⟩, .regular ⟨.polynomial 34,[117, 94, 111, 105, 23],⟨areaIndex (1,4,5),true,(112533/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 86, 92, 89, 17],⟨areaIndex (3,7,9),true,(23799/250000)⟩⟩, .regular ⟨.polynomial 9,[112, 87, 3, 90, 19],⟨areaIndex (0,7,9),true,(78043/500000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 115, 35, 10, 104, 116, 26],⟨areaIndex (1,7,8),true,(103283/1000000)⟩⟩, .regular ⟨.polynomial 28,[105, 7, 28, 11, 12, 116, 27],⟨areaIndex (1,8,9),true,(74059/250000)⟩⟩,
   .regular ⟨.polynomial 29,[90, 11, 29, 118, 93, 117, 88],⟨areaIndex (4,7,8),true,(11791/125000)⟩⟩, .regular ⟨.polynomial 11,[6, 107, 92, 111, 97, 5, 58],⟨areaIndex (3,5,8),true,(154757/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(154757/1000000)⟩, ⟨areaIndex (4,7,8),true,(11791/125000)⟩, ⟨areaIndex (1,8,9),true,(74059/250000)⟩,
   ⟨areaIndex (1,7,8),true,(103283/1000000)⟩, ⟨areaIndex (0,7,9),true,(78043/500000)⟩, ⟨areaIndex (3,7,9),true,(23799/250000)⟩,
   ⟨areaIndex (1,4,5),true,(112533/1000000)⟩, ⟨areaIndex (3,5,7),true,(172403/1000000)⟩, ⟨areaIndex (0,8,9),true,(5093/31250)⟩,
   ⟨areaIndex (0,5,7),true,(78263/250000)⟩, ⟨areaIndex (0,3,9),true,(342001/1000000)⟩, ⟨areaIndex (0,3,5),true,(373189/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[108, 5, 31, 110, 15, 98, 19],⟨areaIndex (3,4,7),true,(38189/200000)⟩⟩, .regular ⟨.polynomial 37,[113, 93, 109, 6, 34, 96, 13],⟨areaIndex (1,7,9),true,(4303/20000)⟩⟩,
   .regular ⟨.polynomial 15,[121, 24, 2],⟨areaIndex (0,3,5),true,(374809/1000000)⟩⟩, .regular ⟨.polynomial 16,[123, 7, 8],⟨areaIndex (0,3,9),true,(172141/500000)⟩⟩,
   .regular ⟨.polynomial 17,[114, 7, 102],⟨areaIndex (1,3,8),true,(289283/1000000)⟩⟩, .regular ⟨.polynomial 31,[113, 8, 6],⟨areaIndex (1,4,7),true,(290611/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[92, 4, 101],⟨areaIndex (1,4,7),false,(117231/200000)⟩⟩, .regular ⟨.polynomial 32,[8, 102, 99],⟨areaIndex (4,8,9),true,(35041/125000)⟩⟩,
   .regular ⟨.polynomial 18,[21],⟨areaIndex (0,1,3),false,(114941/200000)⟩⟩, .regular ⟨.polynomial 18,[23],⟨areaIndex (0,3,4),false,(645293/1000000)⟩⟩,
   .support 20 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [6, 1] ⟨areaIndex (1,3,9),true,(150869/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 121, 131, 28, 74, 1],⟨areaIndex (0,4,7),false,(242983/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(242983/500000)⟩, ⟨areaIndex (1,3,9),true,(150869/1000000)⟩, ⟨areaIndex (0,3,4),false,(645293/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(114941/200000)⟩, ⟨areaIndex (4,8,9),true,(35041/125000)⟩, ⟨areaIndex (1,4,7),false,(117231/200000)⟩,
   ⟨areaIndex (1,4,7),true,(290611/1000000)⟩, ⟨areaIndex (1,3,8),true,(289283/1000000)⟩, ⟨areaIndex (0,3,9),true,(172141/500000)⟩,
   ⟨areaIndex (0,3,5),true,(374809/1000000)⟩, ⟨areaIndex (1,7,9),true,(4303/20000)⟩, ⟨areaIndex (3,4,7),true,(38189/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 122, 132, 29, 9, 123],⟨areaIndex (3,5,7),true,(43239/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[3, 31, 34, 132, 3],⟨areaIndex (3,4,8),false,(447021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 15, 128, 35, 131, 18],⟨areaIndex (0,8,9),true,(166623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[103, 33, 123, 10, 101, 114],⟨areaIndex (4,8,9),false,(502351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[36, 114, 19, 126, 124, 2],⟨areaIndex (4,7,8),false,(265523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[10, 18, 20, 125, 140, 135, 26],⟨areaIndex (0,5,8),true,(127913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[104, 10, 20, 126, 142, 135],⟨areaIndex (0,4,8),true,(105301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[105, 11, 21, 127, 107, 8],⟨areaIndex (1,3,8),false,(63161/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[106, 12, 22, 128, 106],⟨areaIndex (1,8,9),false,(520977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[107, 13, 23, 129, 133, 120],⟨areaIndex (3,4,8),true,(227211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[83, 9, 126, 127, 148, 36, 145],⟨areaIndex (0,1,7),true,(173503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[7, 115, 118, 24, 140, 8],⟨areaIndex (0,7,9),true,(79663/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(79663/500000)⟩, ⟨areaIndex (0,1,7),true,(173503/1000000)⟩, ⟨areaIndex (3,4,8),true,(227211/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(520977/1000000)⟩, ⟨areaIndex (1,3,8),false,(63161/125000)⟩, ⟨areaIndex (0,4,8),true,(105301/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(127913/1000000)⟩, ⟨areaIndex (4,7,8),false,(265523/1000000)⟩, ⟨areaIndex (4,8,9),false,(502351/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(166623/1000000)⟩, ⟨areaIndex (3,4,8),false,(447021/1000000)⟩, ⟨areaIndex (3,5,7),true,(43239/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 0,[122, 25],⟨areaIndex (1,3,4),true,(347089/500000)⟩⟩, .regular ⟨.polynomial 22,[28, 117],⟨areaIndex (1,4,9),true,(703133/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 146, 136],⟨areaIndex (0,1,3),true,(359503/1000000)⟩⟩, .regular ⟨.polynomial 33,[146, 8, 5],⟨areaIndex (0,3,4),true,(53189/125000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 147, 9],⟨areaIndex (3,4,8),false,(27937/62500)⟩⟩, .regular ⟨.polynomial 24,[148, 11, 29],⟨areaIndex (0,3,5),true,(37567/100000)⟩⟩,
   .regular ⟨.polynomial 25,[150, 6, 35],⟨areaIndex (0,3,9),true,(173761/500000)⟩⟩, .regular ⟨.polynomial 26,[13, 145, 124],⟨areaIndex (0,5,7),true,(313913/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 8, 149, 146, 20],⟨areaIndex (0,8,9),true,(33467/200000)⟩⟩, .regular ⟨.polynomial 39,[6, 39, 156, 8, 120],⟨areaIndex (0,1,4),true,(106057/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 144, 154, 145, 25],⟨areaIndex (3,5,7),true,(21637/125000)⟩⟩, .regular ⟨.polynomial 34,[1, 136, 153, 10, 25],⟨areaIndex (1,4,5),true,(11533/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(11533/100000)⟩, ⟨areaIndex (3,5,7),true,(21637/125000)⟩, ⟨areaIndex (0,1,4),true,(106057/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(33467/200000)⟩, ⟨areaIndex (0,5,7),true,(313913/1000000)⟩, ⟨areaIndex (0,3,9),true,(173761/500000)⟩,
   ⟨areaIndex (0,3,5),true,(37567/100000)⟩, ⟨areaIndex (3,4,8),false,(27937/62500)⟩, ⟨areaIndex (0,3,4),true,(53189/125000)⟩,
   ⟨areaIndex (0,1,3),true,(359503/1000000)⟩, ⟨areaIndex (1,4,9),true,(703133/1000000)⟩, ⟨areaIndex (1,3,4),true,(347089/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[2, 28, 153, 144, 122],⟨areaIndex (0,4,8),true,(52707/500000)⟩⟩, .regular ⟨.polynomial 6,[12, 29, 145, 136, 123],⟨areaIndex (3,4,8),true,(227267/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[37, 130, 136, 133, 21],⟨areaIndex (3,7,9),true,(24863/250000)⟩⟩, .regular ⟨.polynomial 9,[156, 131, 6, 134, 23],⟨areaIndex (0,7,9),true,(79729/500000)⟩⟩,
   .regular ⟨.polynomial 36,[34, 159, 41, 13, 148, 160, 30],⟨areaIndex (1,7,8),true,(107837/1000000)⟩⟩, .regular ⟨.polynomial 28,[149, 10, 33, 14, 15, 160, 31],⟨areaIndex (1,8,9),true,(76899/250000)⟩⟩,
   .regular ⟨.polynomial 29,[134, 14, 34, 162, 137, 161, 132],⟨areaIndex (4,7,8),true,(47191/500000)⟩⟩, .regular ⟨.polynomial 11,[8, 151, 136, 18, 141, 7, 36],⟨areaIndex (3,5,8),true,(155901/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[152, 5, 36, 154, 18, 142, 23],⟨areaIndex (3,4,7),true,(193311/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 137, 153, 6, 40, 140, 16],⟨areaIndex (1,7,9),true,(56327/250000)⟩⟩,
   .regular ⟨.polynomial 14,[165, 9, 8],⟨areaIndex (0,3,4),true,(425681/1000000)⟩⟩, .regular ⟨.polynomial 15,[166, 29, 3],⟨areaIndex (0,3,5),true,(188407/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(188407/500000)⟩, ⟨areaIndex (0,3,4),true,(425681/1000000)⟩, ⟨areaIndex (1,7,9),true,(56327/250000)⟩,
   ⟨areaIndex (3,4,7),true,(193311/1000000)⟩, ⟨areaIndex (3,5,8),true,(155901/1000000)⟩, ⟨areaIndex (4,7,8),true,(47191/500000)⟩,
   ⟨areaIndex (1,8,9),true,(76899/250000)⟩, ⟨areaIndex (1,7,8),true,(107837/1000000)⟩, ⟨areaIndex (0,7,9),true,(79729/500000)⟩,
   ⟨areaIndex (3,7,9),true,(24863/250000)⟩, ⟨areaIndex (3,4,8),true,(227267/1000000)⟩, ⟨areaIndex (0,4,8),true,(52707/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 16,[168, 8, 9],⟨areaIndex (0,3,9),true,(35191/100000)⟩⟩, .regular ⟨.polynomial 17,[159, 8, 147],⟨areaIndex (1,3,8),true,(293837/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[158, 9, 7],⟨areaIndex (1,4,7),true,(295219/1000000)⟩⟩, .regular ⟨.polynomial 38,[137, 5, 146],⟨areaIndex (1,4,7),false,(575997/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[160, 138, 10],⟨areaIndex (4,8,9),false,(493709/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 148, 145],⟨areaIndex (4,8,9),true,(140191/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (0,1,3),false,(574319/1000000)⟩⟩, .regular ⟨.polynomial 18,[28],⟨areaIndex (0,3,4),false,(640497/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[31],⟨areaIndex (0,1,4),false,(152911/500000)⟩⟩, .regular ⟨.polynomial 19,[23],⟨areaIndex (1,3,4),false,(893943/1000000)⟩⟩,
   .support 20 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 3] ⟨areaIndex (1,3,9),true,(30869/200000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 169, 179, 36, 2, 3],⟨areaIndex (0,4,7),false,(482587/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(482587/1000000)⟩, ⟨areaIndex (1,3,9),true,(30869/200000)⟩, ⟨areaIndex (1,3,4),false,(893943/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(152911/500000)⟩, ⟨areaIndex (0,3,4),false,(640497/1000000)⟩, ⟨areaIndex (0,1,3),false,(574319/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(140191/500000)⟩, ⟨areaIndex (4,8,9),false,(493709/1000000)⟩, ⟨areaIndex (1,4,7),false,(575997/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(295219/1000000)⟩, ⟨areaIndex (1,3,8),true,(293837/1000000)⟩, ⟨areaIndex (0,3,9),true,(35191/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 170, 180, 37, 12, 171],⟨areaIndex (3,5,7),true,(173397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 23, 24, 180, 5],⟨areaIndex (3,4,8),false,(442083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 19, 176, 25, 179, 22],⟨areaIndex (0,8,9),true,(42143/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[43, 161, 22, 173, 171, 1],⟨areaIndex (4,7,8),false,(262233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 21, 23, 172, 187, 182, 32],⟨areaIndex (0,5,8),true,(32167/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[151, 11, 23, 173, 31, 182],⟨areaIndex (0,4,8),true,(5271/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[152, 12, 24, 174, 8, 7],⟨areaIndex (1,3,8),false,(252331/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[153, 13, 25, 175, 153],⟨areaIndex (1,8,9),false,(520923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[154, 14, 26, 176, 43, 167],⟨areaIndex (3,4,8),true,(227309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[130, 8, 173, 174, 195, 42, 192],⟨areaIndex (0,1,7),true,(87489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 162, 165, 27, 187, 7],⟨areaIndex (0,7,9),true,(81241/500000)⟩⟩, .regular ⟨.polynomial 0,[169, 28],⟨areaIndex (1,3,4),true,(86779/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(86779/125000)⟩, ⟨areaIndex (0,7,9),true,(81241/500000)⟩, ⟨areaIndex (0,1,7),true,(87489/500000)⟩,
   ⟨areaIndex (3,4,8),true,(227309/1000000)⟩, ⟨areaIndex (1,8,9),false,(520923/1000000)⟩, ⟨areaIndex (1,3,8),false,(252331/500000)⟩,
   ⟨areaIndex (0,4,8),true,(5271/50000)⟩, ⟨areaIndex (0,5,8),true,(32167/250000)⟩, ⟨areaIndex (4,7,8),false,(262233/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(42143/250000)⟩, ⟨areaIndex (3,4,8),false,(442083/1000000)⟩, ⟨areaIndex (3,5,7),true,(173397/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[31, 164],⟨areaIndex (1,4,9),true,(707687/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 193, 183],⟨areaIndex (0,1,3),true,(180489/500000)⟩⟩,
   .regular ⟨.polynomial 33,[193, 8, 5],⟨areaIndex (0,3,4),true,(425729/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 194, 9],⟨areaIndex (3,4,8),false,(442077/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[195, 11, 32],⟨areaIndex (0,3,5),true,(377569/1000000)⟩⟩, .regular ⟨.polynomial 25,[197, 6, 38],⟨areaIndex (0,3,9),true,(177467/500000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 192, 171],⟨areaIndex (0,5,7),true,(78667/250000)⟩⟩, .regular ⟨.polynomial 27,[13, 8, 196, 193, 19],⟨areaIndex (0,8,9),true,(33847/200000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 44, 203, 8, 167],⟨areaIndex (0,1,4),true,(107249/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 191, 201, 192, 26],⟨areaIndex (3,5,7),true,(2169/12500)⟩⟩,
   .regular ⟨.polynomial 34,[1, 183, 200, 10, 26],⟨areaIndex (1,4,5),true,(58187/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 29, 200, 191, 169],⟨areaIndex (0,4,8),true,(52897/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(52897/500000)⟩, ⟨areaIndex (1,4,5),true,(58187/500000)⟩, ⟨areaIndex (3,5,7),true,(2169/12500)⟩,
   ⟨areaIndex (0,1,4),true,(107249/1000000)⟩, ⟨areaIndex (0,8,9),true,(33847/200000)⟩, ⟨areaIndex (0,5,7),true,(78667/250000)⟩,
   ⟨areaIndex (0,3,9),true,(177467/500000)⟩, ⟨areaIndex (0,3,5),true,(377569/1000000)⟩, ⟨areaIndex (3,4,8),false,(442077/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(425729/1000000)⟩, ⟨areaIndex (0,1,3),true,(180489/500000)⟩, ⟨areaIndex (1,4,9),true,(707687/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 6,[12, 30, 192, 183, 170],⟨areaIndex (3,4,8),true,(113663/500000)⟩⟩, .regular ⟨.polynomial 35,[40, 177, 183, 180, 21],⟨areaIndex (3,7,9),true,(101539/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[203, 178, 6, 181, 33],⟨areaIndex (0,7,9),true,(162607/1000000)⟩⟩, .regular ⟨.polynomial 36,[36, 206, 44, 13, 195, 207, 31],⟨areaIndex (1,7,8),true,(54781/500000)⟩⟩,
   .regular ⟨.polynomial 28,[196, 10, 34, 14, 15, 207, 32],⟨areaIndex (1,8,9),true,(39039/125000)⟩⟩, .regular ⟨.polynomial 29,[181, 14, 35, 209, 184, 208, 179],⟨areaIndex (4,7,8),true,(47207/500000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 198, 183, 18, 188, 7, 38],⟨areaIndex (3,5,8),true,(9931/62500)⟩⟩, .regular ⟨.polynomial 30,[199, 5, 37, 201, 18, 189, 23],⟨areaIndex (3,4,7),true,(97263/500000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 184, 200, 6, 42, 187, 16],⟨areaIndex (1,7,9),true,(229221/1000000)⟩⟩, .regular ⟨.polynomial 14,[212, 9, 8],⟨areaIndex (0,3,4),true,(10653/25000)⟩⟩,
   .regular ⟨.polynomial 15,[213, 29, 3],⟨areaIndex (0,3,5),true,(95141/250000)⟩⟩, .regular ⟨.polynomial 16,[215, 8, 9],⟨areaIndex (0,3,9),true,(178573/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(178573/500000)⟩, ⟨areaIndex (0,3,5),true,(95141/250000)⟩, ⟨areaIndex (0,3,4),true,(10653/25000)⟩,
   ⟨areaIndex (1,7,9),true,(229221/1000000)⟩, ⟨areaIndex (3,4,7),true,(97263/500000)⟩, ⟨areaIndex (3,5,8),true,(9931/62500)⟩,
   ⟨areaIndex (4,7,8),true,(47207/500000)⟩, ⟨areaIndex (1,8,9),true,(39039/125000)⟩, ⟨areaIndex (1,7,8),true,(54781/500000)⟩,
   ⟨areaIndex (0,7,9),true,(162607/1000000)⟩, ⟨areaIndex (3,7,9),true,(101539/1000000)⟩, ⟨areaIndex (3,4,8),true,(113663/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[206, 8, 194],⟨areaIndex (1,3,8),true,(147781/500000)⟩⟩, .regular ⟨.polynomial 31,[205, 9, 7],⟨areaIndex (1,4,7),true,(18561/62500)⟩⟩,
   .regular ⟨.polynomial 38,[184, 5, 193],⟨areaIndex (1,4,7),false,(143021/250000)⟩⟩, .regular ⟨.polynomial 40,[207, 185, 10],⟨areaIndex (4,8,9),false,(488993/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 195, 192],⟨areaIndex (4,8,9),true,(140207/500000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (0,1,3),false,(14347/25000)⟩⟩,
   .regular ⟨.polynomial 18,[28],⟨areaIndex (0,3,4),false,(319511/500000)⟩⟩, .regular ⟨.polynomial 19,[31],⟨areaIndex (0,1,4),false,(38221/125000)⟩⟩,
   .regular ⟨.polynomial 19,[23],⟨areaIndex (1,3,4),false,(892751/1000000)⟩⟩, .support 20 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 3] ⟨areaIndex (1,3,9),true,(31359/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 216, 226, 36, 2, 3],⟨areaIndex (0,4,7),false,(481461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 217, 227, 37, 12, 218],⟨areaIndex (3,5,7),true,(87069/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(87069/500000)⟩, ⟨areaIndex (0,4,7),false,(481461/1000000)⟩, ⟨areaIndex (1,3,9),true,(31359/200000)⟩,
   ⟨areaIndex (1,3,4),false,(892751/1000000)⟩, ⟨areaIndex (0,1,4),false,(38221/125000)⟩, ⟨areaIndex (0,3,4),false,(319511/500000)⟩,
   ⟨areaIndex (0,1,3),false,(14347/25000)⟩, ⟨areaIndex (4,8,9),true,(140207/500000)⟩, ⟨areaIndex (4,8,9),false,(488993/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(143021/250000)⟩, ⟨areaIndex (1,4,7),true,(18561/62500)⟩, ⟨areaIndex (1,3,8),true,(147781/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 23, 24, 227, 5],⟨areaIndex (3,4,8),false,(110057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 19, 223, 25, 226, 22],⟨areaIndex (0,8,9),true,(21223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[43, 208, 22, 220, 218, 1],⟨areaIndex (4,7,8),false,(130419/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 21, 23, 219, 234, 229, 32],⟨areaIndex (0,5,8),true,(25807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[198, 11, 23, 220, 31, 229],⟨areaIndex (0,4,8),true,(52899/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[199, 12, 24, 221, 8, 7],⟨areaIndex (1,3,8),false,(503681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[200, 13, 25, 222, 200],⟨areaIndex (1,8,9),false,(520891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[201, 14, 26, 223, 43, 214],⟨areaIndex (3,4,8),true,(227351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[177, 8, 220, 221, 242, 42, 239],⟨areaIndex (0,1,7),true,(21929/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 209, 212, 27, 234, 7],⟨areaIndex (0,7,9),true,(4107/25000)⟩⟩,
   .regular ⟨.polynomial 0,[216, 28],⟨areaIndex (1,3,4),true,(86783/125000)⟩⟩, .regular ⟨.polynomial 22,[31, 211],⟨areaIndex (1,4,9),true,(177353/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(177353/250000)⟩, ⟨areaIndex (1,3,4),true,(86783/125000)⟩, ⟨areaIndex (0,7,9),true,(4107/25000)⟩,
   ⟨areaIndex (0,1,7),true,(21929/125000)⟩, ⟨areaIndex (3,4,8),true,(227351/1000000)⟩, ⟨areaIndex (1,8,9),false,(520891/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(503681/1000000)⟩, ⟨areaIndex (0,4,8),true,(52899/500000)⟩, ⟨areaIndex (0,5,8),true,(25807/200000)⟩,
   ⟨areaIndex (4,7,8),false,(130419/500000)⟩, ⟨areaIndex (0,8,9),true,(21223/125000)⟩, ⟨areaIndex (3,4,8),false,(110057/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 23,[3, 240, 230],⟨areaIndex (0,1,3),true,(45179/125000)⟩⟩, .regular ⟨.polynomial 33,[240, 8, 5],⟨areaIndex (0,3,4),true,(426149/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 241, 9],⟨areaIndex (3,4,8),false,(13757/31250)⟩⟩, .regular ⟨.polynomial 24,[242, 11, 32],⟨areaIndex (0,3,5),true,(380931/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[244, 6, 38],⟨areaIndex (0,3,9),true,(358819/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 239, 218],⟨areaIndex (0,5,7),true,(63007/200000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 8, 243, 240, 19],⟨areaIndex (0,8,9),true,(170153/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 44, 250, 8, 214],⟨areaIndex (0,1,4),true,(53843/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 238, 248, 239, 26],⟨areaIndex (3,5,7),true,(174197/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 230, 247, 10, 26],⟨areaIndex (1,4,5),true,(116711/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 29, 247, 238, 216],⟨areaIndex (0,4,8),true,(21187/200000)⟩⟩, .regular ⟨.polynomial 6,[12, 30, 239, 230, 217],⟨areaIndex (3,4,8),true,(227361/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(227361/1000000)⟩, ⟨areaIndex (0,4,8),true,(21187/200000)⟩, ⟨areaIndex (1,4,5),true,(116711/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(174197/1000000)⟩, ⟨areaIndex (0,1,4),true,(53843/500000)⟩, ⟨areaIndex (0,8,9),true,(170153/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(63007/200000)⟩, ⟨areaIndex (0,3,9),true,(358819/1000000)⟩, ⟨areaIndex (0,3,5),true,(380931/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(13757/31250)⟩, ⟨areaIndex (0,3,4),true,(426149/1000000)⟩, ⟨areaIndex (0,1,3),true,(45179/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[40, 224, 230, 227, 21],⟨areaIndex (3,7,9),true,(20503/200000)⟩⟩, .regular ⟨.polynomial 9,[250, 225, 6, 228, 33],⟨areaIndex (0,7,9),true,(3287/20000)⟩⟩,
   .regular ⟨.polynomial 36,[36, 253, 44, 13, 242, 254, 31],⟨areaIndex (1,7,8),true,(22031/200000)⟩⟩, .regular ⟨.polynomial 28,[243, 10, 34, 14, 15, 254, 32],⟨areaIndex (1,8,9),true,(314067/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[228, 14, 35, 256, 231, 255, 226],⟨areaIndex (4,7,8),true,(23617/250000)⟩⟩, .regular ⟨.polynomial 11,[8, 245, 230, 18, 235, 7, 38],⟨areaIndex (3,5,8),true,(160153/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[246, 5, 37, 248, 18, 236, 23],⟨areaIndex (3,4,7),true,(97513/500000)⟩⟩, .regular ⟨.polynomial 37,[20, 231, 247, 6, 42, 234, 16],⟨areaIndex (1,7,9),true,(230763/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[259, 9, 8],⟨areaIndex (0,3,4),true,(53287/125000)⟩⟩, .regular ⟨.polynomial 15,[260, 29, 3],⟨areaIndex (0,3,5),true,(95547/250000)⟩⟩,
   .regular ⟨.polynomial 16,[262, 8, 9],⟨areaIndex (0,3,9),true,(71973/200000)⟩⟩, .regular ⟨.polynomial 17,[253, 8, 241],⟨areaIndex (1,3,8),true,(59231/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(59231/200000)⟩, ⟨areaIndex (0,3,9),true,(71973/200000)⟩, ⟨areaIndex (0,3,5),true,(95547/250000)⟩,
   ⟨areaIndex (0,3,4),true,(53287/125000)⟩, ⟨areaIndex (1,7,9),true,(230763/1000000)⟩, ⟨areaIndex (3,4,7),true,(97513/500000)⟩,
   ⟨areaIndex (3,5,8),true,(160153/1000000)⟩, ⟨areaIndex (4,7,8),true,(23617/250000)⟩, ⟨areaIndex (1,8,9),true,(314067/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(22031/200000)⟩, ⟨areaIndex (0,7,9),true,(3287/20000)⟩, ⟨areaIndex (3,7,9),true,(20503/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[252, 9, 7],⟨areaIndex (1,4,7),true,(297623/1000000)⟩⟩, .regular ⟨.polynomial 38,[231, 5, 240],⟨areaIndex (1,4,7),false,(285271/500000)⟩⟩,
   .regular ⟨.polynomial 40,[254, 232, 10],⟨areaIndex (4,8,9),false,(243619/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 242, 239],⟨areaIndex (4,8,9),true,(70117/250000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (0,1,3),false,(71713/125000)⟩⟩, .regular ⟨.polynomial 18,[28],⟨areaIndex (0,3,4),false,(79821/125000)⟩⟩,
   .regular ⟨.polynomial 19,[31],⟨areaIndex (0,1,4),false,(38217/125000)⟩⟩, .regular ⟨.polynomial 19,[23],⟨areaIndex (1,3,4),false,(446157/500000)⟩⟩,
   .support 20 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 3] ⟨areaIndex (1,3,9),true,(3161/20000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 263, 273, 36, 2, 3],⟨areaIndex (0,4,7),false,(4811/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 264, 274, 37, 12, 265],⟨areaIndex (3,5,7),true,(87227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 23, 24, 274, 5],⟨areaIndex (3,4,8),false,(439633/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(439633/1000000)⟩, ⟨areaIndex (3,5,7),true,(87227/500000)⟩, ⟨areaIndex (0,4,7),false,(4811/10000)⟩,
   ⟨areaIndex (1,3,9),true,(3161/20000)⟩, ⟨areaIndex (1,3,4),false,(446157/500000)⟩, ⟨areaIndex (0,1,4),false,(38217/125000)⟩,
   ⟨areaIndex (0,3,4),false,(79821/125000)⟩, ⟨areaIndex (0,1,3),false,(71713/125000)⟩, ⟨areaIndex (4,8,9),true,(70117/250000)⟩,
   ⟨areaIndex (4,8,9),false,(243619/500000)⟩, ⟨areaIndex (1,4,7),false,(285271/500000)⟩, ⟨areaIndex (1,4,7),true,(297623/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 19, 270, 25, 273, 22],⟨areaIndex (0,8,9),true,(170343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[43, 255, 22, 267, 265, 1],⟨areaIndex (4,7,8),false,(130057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 21, 23, 266, 281, 276, 32],⟨areaIndex (0,5,8),true,(16149/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[245, 11, 23, 267, 31, 276],⟨areaIndex (0,4,8),true,(52971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[246, 12, 24, 268, 8, 7],⟨areaIndex (1,3,8),false,(251621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[247, 13, 25, 269, 247],⟨areaIndex (1,8,9),false,(520837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[248, 14, 26, 270, 43, 261],⟨areaIndex (3,4,8),true,(227403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[224, 8, 267, 268, 289, 42, 286],⟨areaIndex (0,1,7),true,(175571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 256, 259, 27, 281, 7],⟨areaIndex (0,7,9),true,(82489/500000)⟩⟩, .regular ⟨.polynomial 0,[263, 28],⟨areaIndex (1,3,4),true,(347159/500000)⟩⟩,
   .regular ⟨.polynomial 22,[31, 258],⟨areaIndex (1,4,9),true,(142001/200000)⟩⟩, .regular ⟨.polynomial 23,[3, 287, 277],⟨areaIndex (0,1,3),true,(361571/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(361571/1000000)⟩, ⟨areaIndex (1,4,9),true,(142001/200000)⟩, ⟨areaIndex (1,3,4),true,(347159/500000)⟩,
   ⟨areaIndex (0,7,9),true,(82489/500000)⟩, ⟨areaIndex (0,1,7),true,(175571/1000000)⟩, ⟨areaIndex (3,4,8),true,(227403/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(520837/1000000)⟩, ⟨areaIndex (1,3,8),false,(251621/500000)⟩, ⟨areaIndex (0,4,8),true,(52971/500000)⟩,
   ⟨areaIndex (0,5,8),true,(16149/125000)⟩, ⟨areaIndex (4,7,8),false,(130057/500000)⟩, ⟨areaIndex (0,8,9),true,(170343/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[287, 8, 5],⟨areaIndex (0,3,4),true,(85269/200000)⟩⟩, .regular ⟨.polynomial 33,[19, 288, 9],⟨areaIndex (3,4,8),false,(219813/500000)⟩⟩,
   .regular ⟨.polynomial 24,[289, 11, 32],⟨areaIndex (0,3,5),true,(76469/200000)⟩⟩, .regular ⟨.polynomial 25,[291, 6, 38],⟨areaIndex (0,3,9),true,(360493/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 286, 265],⟨areaIndex (0,5,7),true,(39399/125000)⟩⟩, .regular ⟨.polynomial 27,[13, 8, 290, 287, 19],⟨areaIndex (0,8,9),true,(42621/250000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 44, 297, 8, 261],⟨areaIndex (0,1,4),true,(10783/100000)⟩⟩, .regular ⟨.polynomial 4,[4, 285, 295, 286, 26],⟨areaIndex (3,5,7),true,(2181/12500)⟩⟩,
   .regular ⟨.polynomial 34,[1, 277, 294, 10, 26],⟨areaIndex (1,4,5),true,(116823/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 29, 294, 285, 263],⟨areaIndex (0,4,8),true,(105987/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 30, 286, 277, 264],⟨areaIndex (3,4,8),true,(11371/50000)⟩⟩, .regular ⟨.polynomial 35,[40, 271, 277, 274, 21],⟨areaIndex (3,7,9),true,(102979/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(102979/1000000)⟩, ⟨areaIndex (3,4,8),true,(11371/50000)⟩, ⟨areaIndex (0,4,8),true,(105987/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(116823/1000000)⟩, ⟨areaIndex (3,5,7),true,(2181/12500)⟩, ⟨areaIndex (0,1,4),true,(10783/100000)⟩,
   ⟨areaIndex (0,8,9),true,(42621/250000)⟩, ⟨areaIndex (0,5,7),true,(39399/125000)⟩, ⟨areaIndex (0,3,9),true,(360493/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(76469/200000)⟩, ⟨areaIndex (3,4,8),false,(219813/500000)⟩, ⟨areaIndex (0,3,4),true,(85269/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 9,[297, 272, 6, 275, 33],⟨areaIndex (0,7,9),true,(33001/200000)⟩⟩, .regular ⟨.polynomial 36,[36, 300, 44, 13, 289, 301, 31],⟨areaIndex (1,7,8),true,(110379/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[290, 10, 34, 14, 15, 301, 32],⟨areaIndex (1,8,9),true,(39339/125000)⟩⟩, .regular ⟨.polynomial 29,[275, 14, 35, 303, 278, 302, 273],⟨areaIndex (4,7,8),true,(94497/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 292, 277, 18, 282, 7, 38],⟨areaIndex (3,5,8),true,(160659/1000000)⟩⟩, .regular ⟨.polynomial 30,[293, 5, 37, 295, 18, 283, 23],⟨areaIndex (3,4,7),true,(39049/200000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 278, 294, 6, 42, 281, 16],⟨areaIndex (1,7,9),true,(14457/62500)⟩⟩, .regular ⟨.polynomial 14,[306, 9, 8],⟨areaIndex (0,3,4),true,(426407/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[307, 29, 3],⟨areaIndex (0,3,5),true,(382851/1000000)⟩⟩, .regular ⟨.polynomial 16,[309, 8, 9],⟨areaIndex (0,3,9),true,(45123/125000)⟩⟩,
   .regular ⟨.polynomial 31,[298, 8, 6],⟨areaIndex (1,4,7),true,(74469/250000)⟩⟩, .regular ⟨.polynomial 38,[277, 4, 286],⟨areaIndex (1,4,7),false,(569993/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(569993/1000000)⟩, ⟨areaIndex (1,4,7),true,(74469/250000)⟩, ⟨areaIndex (0,3,9),true,(45123/125000)⟩,
   ⟨areaIndex (0,3,5),true,(382851/1000000)⟩, ⟨areaIndex (0,3,4),true,(426407/1000000)⟩, ⟨areaIndex (1,7,9),true,(14457/62500)⟩,
   ⟨areaIndex (3,4,7),true,(39049/200000)⟩, ⟨areaIndex (3,5,8),true,(160659/1000000)⟩, ⟨areaIndex (4,7,8),true,(94497/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(39339/125000)⟩, ⟨areaIndex (1,7,8),true,(110379/1000000)⟩, ⟨areaIndex (0,7,9),true,(33001/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 40,[300, 278, 9],⟨areaIndex (4,8,9),false,(486593/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 288, 285],⟨areaIndex (4,8,9),true,(280497/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6],⟨areaIndex (0,1,3),false,(573593/1000000)⟩⟩, .regular ⟨.polynomial 18,[27],⟨areaIndex (0,3,4),false,(638429/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[30],⟨areaIndex (0,1,4),false,(152841/500000)⟩⟩, .regular ⟨.polynomial 19,[22],⟨areaIndex (1,3,4),false,(89217/100000)⟩⟩,
   .support 20 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 3] ⟨areaIndex (1,3,9),true,(158581/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 309, 319, 35, 2, 3],⟨areaIndex (0,4,7),false,(480967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 310, 320, 36, 11, 311],⟨areaIndex (3,5,7),true,(43649/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 22, 23, 320, 5],⟨areaIndex (3,4,8),false,(219721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 18, 316, 24, 319, 21],⟨areaIndex (0,8,9),true,(170553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[42, 301, 21, 313, 311, 1],⟨areaIndex (4,7,8),false,(259837/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(259837/1000000)⟩, ⟨areaIndex (0,8,9),true,(170553/1000000)⟩, ⟨areaIndex (3,4,8),false,(219721/500000)⟩,
   ⟨areaIndex (3,5,7),true,(43649/250000)⟩, ⟨areaIndex (0,4,7),false,(480967/1000000)⟩, ⟨areaIndex (1,3,9),true,(158581/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(89217/100000)⟩, ⟨areaIndex (0,1,4),false,(152841/500000)⟩, ⟨areaIndex (0,3,4),false,(638429/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(573593/1000000)⟩, ⟨areaIndex (4,8,9),true,(280497/1000000)⟩, ⟨areaIndex (4,8,9),false,(486593/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 20, 22, 312, 327, 322, 31],⟨areaIndex (0,5,8),true,(32313/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[291, 11, 22, 313, 30, 322],⟨areaIndex (0,4,8),true,(10599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[292, 12, 23, 314, 8, 7],⟨areaIndex (1,3,8),false,(251537/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[293, 13, 24, 315, 293],⟨areaIndex (1,8,9),false,(65101/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[294, 14, 25, 316, 42, 307],⟨areaIndex (3,4,8),true,(113721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[270, 8, 313, 314, 335, 41, 332],⟨areaIndex (0,1,7),true,(87807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 302, 305, 26, 327, 7],⟨areaIndex (0,7,9),true,(165237/1000000)⟩⟩, .regular ⟨.polynomial 0,[309, 27],⟨areaIndex (1,3,4),true,(694347/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[30, 304],⟨areaIndex (1,4,9),true,(710229/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 333, 323],⟨areaIndex (0,1,3),true,(180807/500000)⟩⟩,
   .regular ⟨.polynomial 33,[333, 8, 5],⟨areaIndex (0,3,4),true,(6663/15625)⟩⟩, .regular ⟨.polynomial 24,[334, 10, 30],⟨areaIndex (0,3,5),true,(382911/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(382911/1000000)⟩, ⟨areaIndex (0,3,4),true,(6663/15625)⟩, ⟨areaIndex (0,1,3),true,(180807/500000)⟩,
   ⟨areaIndex (1,4,9),true,(710229/1000000)⟩, ⟨areaIndex (1,3,4),true,(694347/1000000)⟩, ⟨areaIndex (0,7,9),true,(165237/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(87807/500000)⟩, ⟨areaIndex (3,4,8),true,(113721/500000)⟩, ⟨areaIndex (1,8,9),false,(65101/125000)⟩,
   ⟨areaIndex (1,3,8),false,(251537/500000)⟩, ⟨areaIndex (0,4,8),true,(10599/100000)⟩, ⟨areaIndex (0,5,8),true,(32313/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[336, 5, 36],⟨areaIndex (0,3,9),true,(5644/15625)⟩⟩, .regular ⟨.polynomial 27,[11, 6, 334, 331, 17],⟨areaIndex (0,8,9),true,(34121/200000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 41, 341, 6, 305],⟨areaIndex (0,1,4),true,(107879/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 329, 339, 330, 24],⟨areaIndex (3,5,7),true,(34921/200000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 321, 338, 8, 24],⟨areaIndex (1,4,5),true,(5843/50000)⟩⟩, .regular ⟨.polynomial 5,[2, 27, 338, 329, 307],⟨areaIndex (0,4,8),true,(53003/500000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 28, 330, 321, 308],⟨areaIndex (3,4,8),true,(227451/1000000)⟩⟩, .regular ⟨.polynomial 35,[37, 315, 321, 318, 19],⟨areaIndex (3,7,9),true,(103167/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[341, 316, 6, 319, 31],⟨areaIndex (0,7,9),true,(165247/1000000)⟩⟩, .regular ⟨.polynomial 36,[34, 344, 41, 11, 333, 345, 29],⟨areaIndex (1,7,8),true,(110463/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[334, 9, 32, 12, 13, 345, 30],⟨areaIndex (1,8,9),true,(157477/500000)⟩⟩, .regular ⟨.polynomial 29,[319, 12, 33, 347, 322, 346, 317],⟨areaIndex (4,7,8),true,(94511/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(94511/1000000)⟩, ⟨areaIndex (1,8,9),true,(157477/500000)⟩, ⟨areaIndex (1,7,8),true,(110463/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(165247/1000000)⟩, ⟨areaIndex (3,7,9),true,(103167/1000000)⟩, ⟨areaIndex (3,4,8),true,(227451/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(53003/500000)⟩, ⟨areaIndex (1,4,5),true,(5843/50000)⟩, ⟨areaIndex (3,5,7),true,(34921/200000)⟩,
   ⟨areaIndex (0,1,4),true,(107879/1000000)⟩, ⟨areaIndex (0,8,9),true,(34121/200000)⟩, ⟨areaIndex (0,3,9),true,(5644/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 11,[8, 336, 321, 16, 326, 7, 36],⟨areaIndex (3,5,8),true,(40211/250000)⟩⟩, .regular ⟨.polynomial 30,[337, 5, 35, 339, 16, 327, 21],⟨areaIndex (3,4,7),true,(39067/200000)⟩⟩,
   .regular ⟨.polynomial 14,[349, 8, 7],⟨areaIndex (0,3,4),true,(426457/1000000)⟩⟩, .regular ⟨.polynomial 15,[350, 26, 2],⟨areaIndex (0,3,5),true,(47887/125000)⟩⟩,
   .regular ⟨.polynomial 16,[352, 7, 8],⟨areaIndex (0,3,9),true,(180707/500000)⟩⟩, .regular ⟨.polynomial 31,[341, 7, 5],⟨areaIndex (1,4,7),true,(148987/500000)⟩⟩,
   .regular ⟨.polynomial 40,[342, 320, 7],⟨areaIndex (4,8,9),false,(486351/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 330, 327],⟨areaIndex (4,8,9),true,(280511/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5],⟨areaIndex (0,1,3),false,(573543/1000000)⟩⟩, .regular ⟨.polynomial 18,[23],⟨areaIndex (0,3,4),false,(319193/500000)⟩⟩,
   .regular ⟨.polynomial 19,[26],⟨areaIndex (0,1,4),false,(305653/1000000)⟩⟩, .regular ⟨.polynomial 19,[20],⟨areaIndex (1,3,4),false,(892121/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(892121/1000000)⟩, ⟨areaIndex (0,1,4),false,(305653/1000000)⟩, ⟨areaIndex (0,3,4),false,(319193/500000)⟩,
   ⟨areaIndex (0,1,3),false,(573543/1000000)⟩, ⟨areaIndex (4,8,9),true,(280511/1000000)⟩, ⟨areaIndex (4,8,9),false,(486351/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(148987/500000)⟩, ⟨areaIndex (0,3,9),true,(180707/500000)⟩, ⟨areaIndex (0,3,5),true,(47887/125000)⟩,
   ⟨areaIndex (0,3,4),true,(426457/1000000)⟩, ⟨areaIndex (3,4,7),true,(39067/200000)⟩, ⟨areaIndex (3,5,8),true,(40211/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.support 20 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [7, 3] ⟨areaIndex (1,3,9),true,(158787/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 351, 361, 31, 2, 3],⟨areaIndex (0,4,7),false,(12023/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 352, 362, 32, 10, 353],⟨areaIndex (3,5,7),true,(174651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 20, 21, 362, 5],⟨areaIndex (3,4,8),false,(21969/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 16, 358, 22, 361, 19],⟨areaIndex (0,8,9),true,(170629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[38, 343, 19, 355, 353, 1],⟨areaIndex (4,7,8),false,(129869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[332, 10, 19, 354, 27, 363],⟨areaIndex (0,4,8),true,(106007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[333, 11, 20, 355, 7, 6],⟨areaIndex (1,3,8),false,(50301/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[334, 12, 21, 356, 334],⟨areaIndex (1,8,9),false,(260397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[335, 13, 22, 357, 37, 348],⟨areaIndex (3,4,8),true,(113731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[311, 7, 354, 355, 376, 36, 373],⟨areaIndex (0,1,7),true,(175627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[16, 343, 346, 23, 368, 6],⟨areaIndex (0,7,9),true,(82667/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(82667/500000)⟩, ⟨areaIndex (0,1,7),true,(175627/1000000)⟩, ⟨areaIndex (3,4,8),true,(113731/500000)⟩,
   ⟨areaIndex (1,8,9),false,(260397/500000)⟩, ⟨areaIndex (1,3,8),false,(50301/100000)⟩, ⟨areaIndex (0,4,8),true,(106007/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(129869/500000)⟩, ⟨areaIndex (0,8,9),true,(170629/1000000)⟩, ⟨areaIndex (3,4,8),false,(21969/50000)⟩,
   ⟨areaIndex (3,5,7),true,(174651/1000000)⟩, ⟨areaIndex (0,4,7),false,(12023/25000)⟩, ⟨areaIndex (1,3,9),true,(158787/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 0,[350, 24],⟨areaIndex (1,3,4),true,(694361/1000000)⟩⟩, .regular ⟨.polynomial 22,[27, 345],⟨areaIndex (1,4,9),true,(710313/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 374, 364],⟨areaIndex (0,1,3),true,(361627/1000000)⟩⟩, .regular ⟨.polynomial 33,[374, 8, 5],⟨areaIndex (0,3,4),true,(426469/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[376, 4, 32],⟨areaIndex (0,3,9),true,(361501/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 5, 374, 371, 15],⟨areaIndex (0,8,9),true,(170649/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 37, 381, 5, 345],⟨areaIndex (0,1,4),true,(21579/200000)⟩⟩, .regular ⟨.polynomial 5,[0, 23, 376, 367, 345],⟨areaIndex (0,4,8),true,(26503/250000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 24, 368, 359, 346],⟨areaIndex (3,4,8),true,(227467/1000000)⟩⟩, .regular ⟨.polynomial 35,[31, 353, 359, 356, 15],⟨areaIndex (3,7,9),true,(103239/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[379, 354, 4, 357, 27],⟨areaIndex (0,7,9),true,(82669/500000)⟩⟩, .regular ⟨.polynomial 36,[29, 382, 35, 8, 371, 383, 25],⟨areaIndex (1,7,8),true,(55247/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(55247/500000)⟩, ⟨areaIndex (0,7,9),true,(82669/500000)⟩, ⟨areaIndex (3,7,9),true,(103239/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(227467/1000000)⟩, ⟨areaIndex (0,4,8),true,(26503/250000)⟩, ⟨areaIndex (0,1,4),true,(21579/200000)⟩,
   ⟨areaIndex (0,8,9),true,(170649/1000000)⟩, ⟨areaIndex (0,3,9),true,(361501/1000000)⟩, ⟨areaIndex (0,3,4),true,(426469/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(361627/1000000)⟩, ⟨areaIndex (1,4,9),true,(710313/1000000)⟩, ⟨areaIndex (1,3,4),true,(694361/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 28,[372, 7, 28, 9, 10, 383, 26],⟨areaIndex (1,8,9),true,(315043/1000000)⟩⟩, .regular ⟨.polynomial 29,[357, 9, 29, 385, 360, 384, 355],⟨areaIndex (4,7,8),true,(94517/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[374, 4, 30, 376, 12, 364, 17],⟨areaIndex (3,4,7),true,(19537/100000)⟩⟩, .regular ⟨.polynomial 14,[386, 7, 6],⟨areaIndex (0,3,4),true,(426479/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[376, 354, 3],⟨areaIndex (4,8,9),false,(243131/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 364, 361],⟨areaIndex (4,8,9),true,(280517/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (0,1,3),false,(573521/1000000)⟩⟩, .regular ⟨.polynomial 18,[16],⟨areaIndex (0,3,4),false,(638373/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[19],⟨areaIndex (0,1,4),false,(305639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 383, 393, 22, 0, 1],⟨areaIndex (0,4,7),false,(240451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[2, 13, 14, 393, 2],⟨areaIndex (3,4,8),false,(439361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[1, 9, 389, 15, 392, 12],⟨areaIndex (0,8,9),true,(85329/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(85329/500000)⟩, ⟨areaIndex (3,4,8),false,(439361/1000000)⟩, ⟨areaIndex (0,4,7),false,(240451/500000)⟩,
   ⟨areaIndex (0,1,4),false,(305639/1000000)⟩, ⟨areaIndex (0,3,4),false,(638373/1000000)⟩, ⟨areaIndex (0,1,3),false,(573521/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(280517/1000000)⟩, ⟨areaIndex (4,8,9),false,(243131/500000)⟩, ⟨areaIndex (0,3,4),true,(426479/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(19537/100000)⟩, ⟨areaIndex (4,7,8),true,(94517/1000000)⟩, ⟨areaIndex (1,8,9),true,(315043/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[28, 374, 12, 386, 384, 1],⟨areaIndex (4,7,8),false,(259703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[363, 7, 12, 385, 18, 394],⟨areaIndex (0,4,8),true,(106013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[9, 370, 373, 12, 395, 2],⟨areaIndex (0,7,9),true,(16537/100000)⟩⟩, .regular ⟨.polynomial 0,[377, 13],⟨areaIndex (1,3,4),true,(694367/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 1, 397, 394, 6],⟨areaIndex (0,8,9),true,(34133/200000)⟩⟩, .regular ⟨.polynomial 35,[14, 373, 379, 376, 4],⟨areaIndex (3,7,9),true,(20653/200000)⟩⟩,
   .regular ⟨.polynomial 9,[399, 374, 1, 377, 13],⟨areaIndex (0,7,9),true,(165371/1000000)⟩⟩, .regular ⟨.polynomial 16,[403, 0, 1],⟨areaIndex (0,3,9),true,(90409/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(90409/250000)⟩, ⟨areaIndex (0,7,9),true,(165371/1000000)⟩, ⟨areaIndex (3,7,9),true,(20653/200000)⟩,
   ⟨areaIndex (0,8,9),true,(34133/200000)⟩, ⟨areaIndex (1,3,4),true,(694367/1000000)⟩, ⟨areaIndex (0,7,9),true,(16537/100000)⟩,
   ⟨areaIndex (0,4,8),true,(106013/1000000)⟩, ⟨areaIndex (4,7,8),false,(259703/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmpStage1
