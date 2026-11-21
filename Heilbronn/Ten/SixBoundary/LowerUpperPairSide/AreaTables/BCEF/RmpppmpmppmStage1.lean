module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(285409/500000)), ((21139/200000),(261951/500000)), ((46337/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((46169/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((24753/100000),(181481/250000)), ((212863/1000000),(160913/250000)), ((254017/1000000),(907/1000)), ((45259/100000),(883379/1000000)), ((159939/200000),(1)), ((119863/1000000),(298347/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(15001050529/20000000000)⟩, ⟨areaIndex (2,3,5),false,(95690659/100000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(115741033527/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (15001050529/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95690659/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (115741033527/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 1 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 9 1 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 1 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 0 1 4 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,8,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def relation21 : Relation := .fan (1,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,5) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,9) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 4 1 3 5 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation29 : Relation := .fan (2,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 7 2 3 5 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 4 1 5 7 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 40, 9],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[45, 30, 44, 36, 7],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 32, 37, 36, 4],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 18, 34, 30, 6],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 16, 45, 33, 11],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 5,[47, 14, 44, 28, 5],⟨areaIndex (0,4,8),true,(120643/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 15, 35, 29, 6],⟨areaIndex (1,4,8),true,(120643/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 29, 46, 42, 9],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 18, 46, 37, 15],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 25, 38, 35, 9],⟨areaIndex (1,3,9),true,(97581/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 8, 38, 49, 3, 48, 9],⟨areaIndex (1,4,7),true,(121987/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 46, 4, 37, 42, 33, 15],⟨areaIndex (2,8,9),true,(109257/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(109257/1000000)⟩, ⟨areaIndex (1,4,7),true,(121987/1000000)⟩, ⟨areaIndex (1,3,9),true,(97581/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(103717/1000000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩, ⟨areaIndex (1,4,8),true,(120643/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(120643/1000000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (2,3,8),true,(205051/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 27, 35, 45, 48, 30, 13],⟨areaIndex (1,4,8),true,(121679/1000000)⟩⟩, .regular ⟨.polynomial 13,[56, 21, 52, 41, 11, 24, 15],⟨areaIndex (0,7,8),true,(93129/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 21, 23],⟨areaIndex (0,8,9),false,(333247/500000)⟩⟩, .regular ⟨.polynomial 15,[2, 17, 24],⟨areaIndex (1,8,9),false,(339813/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 39, 33],⟨areaIndex (2,3,4),true,(391051/1000000)⟩⟩, .regular ⟨.polynomial 17,[40, 5, 26],⟨areaIndex (2,4,9),true,(295257/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 19,[47],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(608949/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 31, 61, 9, 67, 59, 58],⟨areaIndex (1,2,7),true,(118953/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(118953/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(608949/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩,
   ⟨areaIndex (2,4,9),true,(295257/1000000)⟩, ⟨areaIndex (2,3,4),true,(391051/1000000)⟩, ⟨areaIndex (1,8,9),false,(339813/500000)⟩,
   ⟨areaIndex (0,8,9),false,(333247/500000)⟩, ⟨areaIndex (0,7,8),true,(93129/1000000)⟩, ⟨areaIndex (1,4,8),true,(121679/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[28, 41, 11, 55, 59, 50, 6],⟨areaIndex (2,8,9),true,(78049/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[9, 33, 16, 53, 20, 38, 37],⟨areaIndex (4,5,7),true,(24069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[6, 41, 46, 22, 23, 29],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 1, 48, 51, 4, 6],⟨areaIndex (3,4,7),false,(136877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[9, 37, 3, 51, 20, 35],⟨areaIndex (0,8,9),false,(319959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[10, 38, 4, 52, 35, 34],⟨areaIndex (1,2,8),false,(635441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 41, 44, 47, 64, 19],⟨areaIndex (1,4,8),true,(138603/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 20, 55],⟨areaIndex (1,2,4),true,(16697/50000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 60, 51],⟨areaIndex (1,2,8),true,(304953/1000000)⟩⟩, .regular ⟨.polynomial 23,[57, 54, 7],⟨areaIndex (2,4,5),true,(61269/200000)⟩⟩,
   .regular ⟨.polynomial 24,[57, 9, 43],⟨areaIndex (2,4,9),true,(171049/500000)⟩⟩, .regular ⟨.polynomial 2,[3, 25, 70, 69, 37],⟨areaIndex (1,2,3),true,(108607/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(108607/1000000)⟩, ⟨areaIndex (2,4,9),true,(171049/500000)⟩, ⟨areaIndex (2,4,5),true,(61269/200000)⟩,
   ⟨areaIndex (1,2,8),true,(304953/1000000)⟩, ⟨areaIndex (1,2,4),true,(16697/50000)⟩, ⟨areaIndex (1,4,8),true,(138603/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(635441/1000000)⟩, ⟨areaIndex (0,8,9),false,(319959/500000)⟩, ⟨areaIndex (3,4,7),false,(136877/250000)⟩,
   ⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (4,5,7),true,(24069/200000)⟩, ⟨areaIndex (2,8,9),true,(78049/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 25,[70, 64, 68, 5, 9],⟨areaIndex (1,4,7),true,(134973/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 52, 68, 64, 40],⟨areaIndex (2,3,8),true,(51437/250000)⟩⟩,
   .regular ⟨.polynomial 26,[72, 49, 1, 55, 10],⟨areaIndex (1,4,8),true,(140809/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 4, 78, 74, 41],⟨areaIndex (0,2,9),true,(27209/250000)⟩⟩,
   .regular ⟨.polynomial 27,[73, 63, 55, 8, 71, 6, 17],⟨areaIndex (1,5,8),true,(50227/200000)⟩⟩, .regular ⟨.polynomial 16,[3, 64, 58],⟨areaIndex (2,3,4),true,(97937/250000)⟩⟩,
   .regular ⟨.polynomial 18,[8],⟨areaIndex (2,4,9),false,(138731/200000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 16] ⟨areaIndex (1,2,3),true,(133939/1000000)⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(152063/250000)⟩⟩, .regular ⟨.polynomial 20,[11],⟨areaIndex (2,3,4),false,(138731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[17, 54, 84, 32, 90, 13, 81],⟨areaIndex (1,2,7),true,(123803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[17, 66, 75, 0, 42, 13, 60],⟨areaIndex (4,5,7),true,(126249/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(126249/1000000)⟩, ⟨areaIndex (1,2,7),true,(123803/1000000)⟩, ⟨areaIndex (2,3,4),false,(138731/200000)⟩,
   ⟨areaIndex (2,4,5),false,(152063/250000)⟩, ⟨areaIndex (1,2,3),true,(133939/1000000)⟩, ⟨areaIndex (2,4,9),false,(138731/200000)⟩,
   ⟨areaIndex (2,3,4),true,(97937/250000)⟩, ⟨areaIndex (1,5,8),true,(50227/200000)⟩, ⟨areaIndex (0,2,9),true,(27209/250000)⟩,
   ⟨areaIndex (1,4,8),true,(140809/1000000)⟩, ⟨areaIndex (2,3,8),true,(51437/250000)⟩, ⟨areaIndex (1,4,7),true,(134973/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[52, 65, 9, 79, 83, 74, 13],⟨areaIndex (2,8,9),true,(21339/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[52, 64, 8, 80, 5, 76],⟨areaIndex (2,3,8),true,(3252/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[23, 64, 78, 82, 84, 11],⟨areaIndex (1,4,7),true,(135331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[31, 66, 71, 1, 7, 54],⟨areaIndex (1,3,8),false,(285163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 4, 73, 76, 6, 31],⟨areaIndex (3,4,7),false,(264163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[10, 62, 4, 76, 13, 60],⟨areaIndex (0,8,9),false,(629541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[11, 63, 5, 77, 60, 59],⟨areaIndex (1,2,8),false,(39369/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[12, 64, 6, 78, 9, 81],⟨areaIndex (2,3,8),false,(495187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 67, 70, 73, 90, 5],⟨areaIndex (1,4,8),true,(29197/200000)⟩⟩, .regular ⟨.polynomial 21,[10, 6, 81],⟨areaIndex (1,2,4),true,(176067/500000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 86, 77],⟨areaIndex (1,2,8),true,(309803/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 82, 76],⟨areaIndex (2,3,4),true,(24633/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(24633/62500)⟩, ⟨areaIndex (1,2,8),true,(309803/1000000)⟩, ⟨areaIndex (1,2,4),true,(176067/500000)⟩,
   ⟨areaIndex (1,4,8),true,(29197/200000)⟩, ⟨areaIndex (2,3,8),false,(495187/1000000)⟩, ⟨areaIndex (1,2,8),false,(39369/62500)⟩,
   ⟨areaIndex (0,8,9),false,(629541/1000000)⟩, ⟨areaIndex (3,4,7),false,(264163/500000)⟩, ⟨areaIndex (1,3,8),false,(285163/500000)⟩,
   ⟨areaIndex (1,4,7),true,(135331/1000000)⟩, ⟨areaIndex (2,3,8),true,(3252/15625)⟩, ⟨areaIndex (2,8,9),true,(21339/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 23,[84, 81, 12],⟨areaIndex (2,4,5),true,(312249/1000000)⟩⟩, .regular ⟨.polynomial 24,[84, 12, 70],⟨areaIndex (2,4,9),true,(44589/125000)⟩⟩,
   .regular ⟨.polynomial 25,[96, 90, 94, 5, 10],⟨areaIndex (1,4,7),true,(136971/1000000)⟩⟩, .regular ⟨.polynomial 26,[97, 74, 0, 80, 10],⟨areaIndex (1,4,8),true,(146273/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[62, 2, 103, 99, 66],⟨areaIndex (0,2,9),true,(110403/1000000)⟩⟩, .regular ⟨.polynomial 10,[76, 63, 93, 104, 1, 103, 11],⟨areaIndex (1,4,7),true,(13829/100000)⟩⟩,
   .regular ⟨.polynomial 30,[93, 94, 81, 19, 86, 98, 10],⟨areaIndex (1,5,7),true,(51497/250000)⟩⟩, .regular ⟨.polynomial 27,[100, 90, 82, 9, 98, 6, 21],⟨areaIndex (1,5,8),true,(265849/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 91, 96, 7, 0, 92, 74],⟨areaIndex (5,7,8),true,(93983/1000000)⟩⟩, .regular ⟨.polynomial 32,[90, 88, 0],⟨areaIndex (2,5,8),true,(279983/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (2,4,9),false,(687751/1000000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 19] ⟨areaIndex (1,2,3),true,(68543/500000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(68543/500000)⟩, ⟨areaIndex (2,4,9),false,(687751/1000000)⟩, ⟨areaIndex (2,5,8),true,(279983/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93983/1000000)⟩, ⟨areaIndex (1,5,8),true,(265849/1000000)⟩, ⟨areaIndex (1,5,7),true,(51497/250000)⟩,
   ⟨areaIndex (1,4,7),true,(13829/100000)⟩, ⟨areaIndex (0,2,9),true,(110403/1000000)⟩, ⟨areaIndex (1,4,8),true,(146273/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(136971/1000000)⟩, ⟨areaIndex (2,4,9),true,(44589/125000)⟩, ⟨areaIndex (2,4,5),true,(312249/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(37867/62500)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,3,4),false,(687751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[20, 82, 112, 60, 118, 15, 109],⟨areaIndex (1,2,7),true,(125027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[20, 94, 103, 0, 70, 14, 88],⟨areaIndex (4,5,7),true,(127413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[80, 93, 12, 107, 111, 102, 14],⟨areaIndex (2,8,9),true,(175271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[80, 92, 9, 108, 5, 104],⟨areaIndex (2,3,8),true,(208423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[58, 93, 8, 0, 6, 81],⟨areaIndex (1,3,8),false,(56893/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 3, 100, 103, 5, 58],⟨areaIndex (3,4,7),false,(104717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[9, 89, 3, 103, 15, 87],⟨areaIndex (0,8,9),false,(313589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[10, 90, 4, 104, 87, 86],⟨areaIndex (1,2,8),false,(628651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[11, 91, 5, 105, 8, 108],⟨areaIndex (2,3,8),false,(61147/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 94, 97, 100, 117, 17],⟨areaIndex (1,4,8),true,(18479/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(18479/125000)⟩, ⟨areaIndex (2,3,8),false,(61147/125000)⟩, ⟨areaIndex (1,2,8),false,(628651/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(313589/500000)⟩, ⟨areaIndex (3,4,7),false,(104717/200000)⟩, ⟨areaIndex (1,3,8),false,(56893/100000)⟩,
   ⟨areaIndex (2,3,8),true,(208423/1000000)⟩, ⟨areaIndex (2,8,9),true,(175271/1000000)⟩, ⟨areaIndex (4,5,7),true,(127413/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(125027/1000000)⟩, ⟨areaIndex (2,3,4),false,(687751/1000000)⟩, ⟨areaIndex (2,4,5),false,(37867/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[9, 18, 108],⟨areaIndex (1,2,4),true,(356317/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 113, 104],⟨areaIndex (1,2,8),true,(311027/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 109, 103],⟨areaIndex (2,3,4),true,(394423/1000000)⟩⟩, .regular ⟨.polynomial 23,[111, 108, 11],⟨areaIndex (2,4,5),true,(313413/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[111, 11, 97],⟨areaIndex (2,4,9),true,(361271/1000000)⟩⟩, .regular ⟨.polynomial 7,[87, 0, 128, 124, 91],⟨areaIndex (0,2,9),true,(27723/250000)⟩⟩,
   .regular ⟨.polynomial 10,[101, 88, 118, 129, 6, 128, 9],⟨areaIndex (1,4,7),true,(139043/1000000)⟩⟩, .regular ⟨.polynomial 30,[118, 119, 106, 16, 21, 123, 8],⟨areaIndex (1,5,7),true,(104469/500000)⟩⟩,
   .regular ⟨.polynomial 27,[125, 115, 107, 7, 123, 4, 18],⟨areaIndex (1,5,8),true,(269169/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 116, 121, 5, 0, 117, 99],⟨areaIndex (5,7,8),true,(47437/500000)⟩⟩,
   .regular ⟨.polynomial 32,[115, 113, 0],⟨areaIndex (2,5,8),true,(140437/500000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,9),false,(686587/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(686587/1000000)⟩, ⟨areaIndex (2,5,8),true,(140437/500000)⟩, ⟨areaIndex (5,7,8),true,(47437/500000)⟩,
   ⟨areaIndex (1,5,8),true,(269169/1000000)⟩, ⟨areaIndex (1,5,7),true,(104469/500000)⟩, ⟨areaIndex (1,4,7),true,(139043/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(27723/250000)⟩, ⟨areaIndex (2,4,9),true,(361271/1000000)⟩, ⟨areaIndex (2,4,5),true,(313413/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(394423/1000000)⟩, ⟨areaIndex (1,2,8),true,(311027/1000000)⟩, ⟨areaIndex (1,2,4),true,(356317/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 17] ⟨areaIndex (1,2,3),true,(34513/250000)⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (2,4,5),false,(605577/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (2,3,4),false,(686587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[18, 107, 137, 85, 143, 13, 134],⟨areaIndex (1,2,7),true,(125329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[18, 119, 128, 0, 95, 12, 113],⟨areaIndex (4,5,7),true,(127653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[105, 118, 17, 132, 136, 127, 12],⟨areaIndex (2,8,9),true,(176693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[105, 117, 9, 133, 5, 129],⟨areaIndex (2,3,8),true,(104257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[83, 118, 8, 0, 6, 106],⟨areaIndex (1,3,8),false,(283929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 3, 125, 128, 5, 83],⟨areaIndex (3,4,7),false,(522699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[9, 114, 3, 128, 15, 112],⟨areaIndex (0,8,9),false,(626683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[10, 115, 4, 129, 112, 111],⟨areaIndex (1,2,8),false,(314201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[11, 116, 5, 130, 8, 133],⟨areaIndex (2,3,8),false,(48799/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(48799/100000)⟩, ⟨areaIndex (1,2,8),false,(314201/500000)⟩, ⟨areaIndex (0,8,9),false,(626683/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(522699/1000000)⟩, ⟨areaIndex (1,3,8),false,(283929/500000)⟩, ⟨areaIndex (2,3,8),true,(104257/500000)⟩,
   ⟨areaIndex (2,8,9),true,(176693/1000000)⟩, ⟨areaIndex (4,5,7),true,(127653/1000000)⟩, ⟨areaIndex (1,2,7),true,(125329/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(686587/1000000)⟩, ⟨areaIndex (2,4,5),false,(605577/1000000)⟩, ⟨areaIndex (1,2,3),true,(34513/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 119, 122, 125, 142, 17],⟨areaIndex (1,4,8),true,(148217/1000000)⟩⟩, .regular ⟨.polynomial 33,[137, 15],⟨areaIndex (1,3,5),true,(173681/250000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 19, 134],⟨areaIndex (1,2,4),true,(89343/250000)⟩⟩, .regular ⟨.polynomial 22,[11, 139, 130],⟨areaIndex (1,2,8),true,(311329/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 135, 129],⟨areaIndex (2,3,4),true,(197257/500000)⟩⟩, .regular ⟨.polynomial 23,[137, 134, 12],⟨areaIndex (2,4,5),true,(313653/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[137, 12, 123],⟨areaIndex (2,4,9),true,(362693/1000000)⟩⟩, .regular ⟨.polynomial 7,[113, 0, 154, 150, 117],⟨areaIndex (0,2,9),true,(27761/250000)⟩⟩,
   .regular ⟨.polynomial 10,[127, 114, 144, 155, 7, 154, 10],⟨areaIndex (1,4,7),true,(13921/100000)⟩⟩, .regular ⟨.polynomial 30,[144, 145, 132, 17, 22, 149, 9],⟨areaIndex (1,5,7),true,(104837/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 141, 133, 7, 149, 4, 19],⟨areaIndex (1,5,8),true,(67491/250000)⟩⟩, .regular ⟨.polynomial 31,[1, 142, 147, 5, 0, 143, 125],⟨areaIndex (5,7,8),true,(47543/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(47543/500000)⟩, ⟨areaIndex (1,5,8),true,(67491/250000)⟩, ⟨areaIndex (1,5,7),true,(104837/500000)⟩,
   ⟨areaIndex (1,4,7),true,(13921/100000)⟩, ⟨areaIndex (0,2,9),true,(27761/250000)⟩, ⟨areaIndex (2,4,9),true,(362693/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(313653/1000000)⟩, ⟨areaIndex (2,3,4),true,(197257/500000)⟩, ⟨areaIndex (1,2,8),true,(311329/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(89343/250000)⟩, ⟨areaIndex (1,3,5),true,(173681/250000)⟩, ⟨areaIndex (1,4,8),true,(148217/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[141, 139, 0],⟨areaIndex (2,5,8),true,(140543/500000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,9),false,(686347/1000000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 18] ⟨areaIndex (1,2,3),true,(138513/1000000)⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (2,4,5),false,(302743/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (2,3,4),false,(686347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[19, 133, 163, 111, 169, 13, 160],⟨areaIndex (1,2,7),true,(627/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[19, 145, 154, 0, 121, 12, 139],⟨areaIndex (4,5,7),true,(127703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[131, 144, 18, 158, 162, 153, 12],⟨areaIndex (2,8,9),true,(177137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[131, 143, 9, 159, 5, 155],⟨areaIndex (2,3,8),true,(208557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 2, 150, 153, 4, 108],⟨areaIndex (3,4,7),false,(130627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[8, 139, 2, 153, 14, 137],⟨areaIndex (0,8,9),false,(313287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[9, 140, 3, 154, 137, 136],⟨areaIndex (1,2,8),false,(12567/20000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(12567/20000)⟩, ⟨areaIndex (0,8,9),false,(313287/500000)⟩, ⟨areaIndex (3,4,7),false,(130627/250000)⟩,
   ⟨areaIndex (2,3,8),true,(208557/1000000)⟩, ⟨areaIndex (2,8,9),true,(177137/1000000)⟩, ⟨areaIndex (4,5,7),true,(127703/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(627/5000)⟩, ⟨areaIndex (2,3,4),false,(686347/1000000)⟩, ⟨areaIndex (2,4,5),false,(302743/500000)⟩,
   ⟨areaIndex (1,2,3),true,(138513/1000000)⟩, ⟨areaIndex (2,4,9),false,(686347/1000000)⟩, ⟨areaIndex (2,5,8),true,(140543/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[10, 141, 4, 155, 7, 158],⟨areaIndex (2,3,8),false,(243873/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 144, 147, 150, 167, 16],⟨areaIndex (1,4,8),true,(148301/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[162, 14],⟨areaIndex (1,3,5),true,(86867/125000)⟩⟩, .regular ⟨.polynomial 21,[9, 18, 159],⟨areaIndex (1,2,4),true,(35761/100000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 164, 155],⟨areaIndex (1,2,8),true,(1557/5000)⟩⟩, .regular ⟨.polynomial 29,[8, 160, 154],⟨areaIndex (2,3,4),true,(394557/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[162, 159, 11],⟨areaIndex (2,4,5),true,(313703/1000000)⟩⟩, .regular ⟨.polynomial 24,[162, 11, 148],⟨areaIndex (2,4,9),true,(363137/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[138, 0, 179, 175, 142],⟨areaIndex (0,2,9),true,(27773/250000)⟩⟩, .regular ⟨.polynomial 10,[152, 139, 169, 180, 7, 179, 10],⟨areaIndex (1,4,7),true,(69623/500000)⟩⟩,
   .regular ⟨.polynomial 30,[169, 170, 157, 16, 21, 174, 9],⟨areaIndex (1,5,7),true,(26229/125000)⟩⟩, .regular ⟨.polynomial 27,[8, 166, 158, 7, 174, 4, 18],⟨areaIndex (1,5,8),true,(13507/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(13507/50000)⟩, ⟨areaIndex (1,5,7),true,(26229/125000)⟩, ⟨areaIndex (1,4,7),true,(69623/500000)⟩,
   ⟨areaIndex (0,2,9),true,(27773/250000)⟩, ⟨areaIndex (2,4,9),true,(363137/1000000)⟩, ⟨areaIndex (2,4,5),true,(313703/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(394557/1000000)⟩, ⟨areaIndex (1,2,8),true,(1557/5000)⟩, ⟨areaIndex (1,2,4),true,(35761/100000)⟩,
   ⟨areaIndex (1,3,5),true,(86867/125000)⟩, ⟨areaIndex (1,4,8),true,(148301/1000000)⟩, ⟨areaIndex (2,3,8),false,(243873/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 31,[1, 167, 172, 5, 0, 168, 150],⟨areaIndex (5,7,8),true,(23783/250000)⟩⟩, .regular ⟨.polynomial 32,[166, 164, 0],⟨areaIndex (2,5,8),true,(70283/250000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,9),false,(686297/1000000)⟩⟩, .regular ⟨.polynomial 20,[9],⟨areaIndex (2,4,5),false,(605443/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9],⟨areaIndex (2,3,4),false,(686297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[18, 157, 187, 135, 193, 12, 184],⟨areaIndex (1,2,7),true,(15677/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[18, 169, 178, 0, 145, 11, 163],⟨areaIndex (4,5,7),true,(127713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[155, 168, 17, 182, 186, 177, 11],⟨areaIndex (2,8,9),true,(7091/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[4, 1, 173, 176, 3, 131],⟨areaIndex (3,4,7),false,(261231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[6, 162, 1, 176, 12, 160],⟨areaIndex (0,8,9),false,(626549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[7, 163, 2, 177, 160, 159],⟨areaIndex (1,2,8),false,(628339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[8, 164, 3, 178, 6, 181],⟨areaIndex (2,3,8),false,(97539/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(97539/200000)⟩, ⟨areaIndex (1,2,8),false,(628339/1000000)⟩, ⟨areaIndex (0,8,9),false,(626549/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(261231/500000)⟩, ⟨areaIndex (2,8,9),true,(7091/40000)⟩, ⟨areaIndex (4,5,7),true,(127713/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(15677/125000)⟩, ⟨areaIndex (2,3,4),false,(686297/1000000)⟩, ⟨areaIndex (2,4,5),false,(605443/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(686297/1000000)⟩, ⟨areaIndex (2,5,8),true,(70283/250000)⟩, ⟨areaIndex (5,7,8),true,(23783/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 167, 170, 173, 190, 14],⟨areaIndex (1,4,8),true,(927/6250)⟩⟩, .regular ⟨.polynomial 33,[185, 12],⟨areaIndex (1,3,5),true,(347491/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 16, 182],⟨areaIndex (1,2,4),true,(178831/500000)⟩⟩, .regular ⟨.polynomial 22,[9, 187, 178],⟨areaIndex (1,2,8),true,(38927/125000)⟩⟩,
   .regular ⟨.polynomial 23,[184, 181, 9],⟨areaIndex (2,4,5),true,(313713/1000000)⟩⟩, .regular ⟨.polynomial 24,[184, 9, 170],⟨areaIndex (2,4,9),true,(14531/40000)⟩⟩,
   .regular ⟨.polynomial 10,[173, 160, 190, 201, 5, 200, 8],⟨areaIndex (1,4,7),true,(27851/200000)⟩⟩, .regular ⟨.polynomial 30,[190, 191, 178, 13, 17, 195, 7],⟨areaIndex (1,5,7),true,(104933/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 187, 179, 5, 195, 3, 15],⟨areaIndex (1,5,8),true,(270177/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 188, 193, 4, 0, 189, 171],⟨areaIndex (5,7,8),true,(47571/500000)⟩⟩,
   .regular ⟨.polynomial 32,[187, 185, 0],⟨areaIndex (2,5,8),true,(140571/500000)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (2,4,9),false,(686287/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(686287/1000000)⟩, ⟨areaIndex (2,5,8),true,(140571/500000)⟩, ⟨areaIndex (5,7,8),true,(47571/500000)⟩,
   ⟨areaIndex (1,5,8),true,(270177/1000000)⟩, ⟨areaIndex (1,5,7),true,(104933/500000)⟩, ⟨areaIndex (1,4,7),true,(27851/200000)⟩,
   ⟨areaIndex (2,4,9),true,(14531/40000)⟩, ⟨areaIndex (2,4,5),true,(313713/1000000)⟩, ⟨areaIndex (1,2,8),true,(38927/125000)⟩,
   ⟨areaIndex (1,2,4),true,(178831/500000)⟩, ⟨areaIndex (1,3,5),true,(347491/500000)⟩, ⟨areaIndex (1,4,8),true,(927/6250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[7],⟨areaIndex (2,3,4),false,(686287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[15, 177, 207, 155, 213, 9, 204],⟨areaIndex (1,2,7),true,(125419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[15, 189, 198, 0, 165, 9, 183],⟨areaIndex (4,5,7),true,(25543/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[175, 188, 14, 202, 206, 197, 9],⟨areaIndex (2,8,9),true,(88659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[4, 181, 0, 195, 3, 198],⟨areaIndex (2,3,8),false,(97537/200000)⟩⟩, .regular ⟨.polynomial 33,[201, 7],⟨areaIndex (1,3,5),true,(43437/62500)⟩⟩,
   .regular ⟨.polynomial 21,[4, 11, 198],⟨areaIndex (1,2,4),true,(178837/500000)⟩⟩, .regular ⟨.polynomial 23,[199, 196, 4],⟨areaIndex (2,4,5),true,(62743/200000)⟩⟩,
   .regular ⟨.polynomial 30,[203, 204, 191, 6, 9, 208, 3],⟨areaIndex (1,5,7),true,(209873/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 200, 192, 2, 208, 1, 8],⟨areaIndex (1,5,8),true,(33773/125000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 201, 206, 2, 0, 202, 184],⟨areaIndex (5,7,8),true,(11893/125000)⟩⟩, .regular ⟨.polynomial 33,[207, 0],⟨areaIndex (1,3,5),true,(347497/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(347497/500000)⟩, ⟨areaIndex (5,7,8),true,(11893/125000)⟩, ⟨areaIndex (1,5,8),true,(33773/125000)⟩,
   ⟨areaIndex (1,5,7),true,(209873/1000000)⟩, ⟨areaIndex (2,4,5),true,(62743/200000)⟩, ⟨areaIndex (1,2,4),true,(178837/500000)⟩,
   ⟨areaIndex (1,3,5),true,(43437/62500)⟩, ⟨areaIndex (2,3,8),false,(97537/200000)⟩, ⟨areaIndex (2,8,9),true,(88659/500000)⟩,
   ⟨areaIndex (4,5,7),true,(25543/200000)⟩, ⟨areaIndex (1,2,7),true,(125419/1000000)⟩, ⟨areaIndex (2,3,4),false,(686287/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(347497/500000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmppmStage1
