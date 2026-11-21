module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmppmmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(688187/1000000)), ((21139/200000),(260757/500000)), ((478337/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((478337/1000000),(881577/1000000)), ((18607/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4344/15625),(184993/250000)), ((212863/1000000),(8209/12500)), ((113481/1000000),(73849/100000)), ((45259/100000),(896447/1000000)), ((71/100),(1)), ((119863/1000000),(31689/62500))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(47761958693/62500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(955514659/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(769304675781/1000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(266975952967/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (47761958693/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955514659/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (769304675781/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (266975952967/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 1 2 4 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 9 2 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 7 2 3 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 0 2 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (3,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,3,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (4,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 4 2 5 7 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .six 1 4 2 3 5 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 39, 12],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 20, 15],⟨areaIndex (2,3,8),false,(116703/200000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 43, 48, 47, 10],⟨areaIndex (0,2,5),true,(95139/1000000)⟩⟩, .regular ⟨.polynomial 3,[51, 41, 50, 47, 10],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 40, 48, 44, 10],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[53, 27, 2, 40, 12],⟨areaIndex (1,2,5),true,(103321/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 27, 51, 38, 11],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 7,[1, 30, 39, 31, 7],⟨areaIndex (1,2,3),true,(97031/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 26, 31, 30, 10],⟨areaIndex (2,4,9),true,(817/8000)⟩⟩, .regular ⟨.polynomial 9,[54, 36, 48, 44, 17],⟨areaIndex (2,4,8),true,(14703/125000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 24, 40, 29, 12],⟨areaIndex (1,5,8),true,(26587/125000)⟩⟩, .regular ⟨.polynomial 11,[33, 25, 30, 27, 13],⟨areaIndex (4,5,8),true,(94701/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(94701/1000000)⟩, ⟨areaIndex (1,5,8),true,(26587/125000)⟩, ⟨areaIndex (2,4,8),true,(14703/125000)⟩,
   ⟨areaIndex (2,4,9),true,(817/8000)⟩, ⟨areaIndex (1,2,3),true,(97031/1000000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (1,2,5),true,(103321/1000000)⟩, ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (0,2,5),true,(95139/1000000)⟩, ⟨areaIndex (2,3,8),false,(116703/200000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 60, 31, 59, 2, 58, 13],⟨areaIndex (0,1,8),true,(13837/125000)⟩⟩, .regular ⟨.polynomial 13,[26, 6, 30, 51, 3, 49, 12],⟨areaIndex (2,4,7),true,(121379/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 40, 28, 48, 33, 43, 12],⟨areaIndex (1,5,7),true,(169897/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 52, 53, 32, 8, 28, 22],⟨areaIndex (7,8,9),true,(5871/62500)⟩⟩,
   .regular ⟨.polynomial 16,[41, 27, 32, 33, 40, 29, 17],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 17,[4, 56, 44],⟨areaIndex (0,1,4),true,(37087/125000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 46, 4],⟨areaIndex (1,2,4),true,(307379/1000000)⟩⟩, .regular ⟨.polynomial 19,[48, 45, 2],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 3, 31],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 34, 32],⟨areaIndex (4,5,7),true,(280701/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[53],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[45],⟨areaIndex (2,4,9),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(280701/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (1,2,4),true,(307379/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(37087/125000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (7,8,9),true,(5871/62500)⟩,
   ⟨areaIndex (1,5,7),true,(169897/1000000)⟩, ⟨areaIndex (2,4,7),true,(121379/1000000)⟩, ⟨areaIndex (0,1,8),true,(13837/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[49],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[48],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 54, 66, 14, 75, 34],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 55, 67, 15, 24, 34],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 56, 68, 16, 74, 10],⟨areaIndex (2,4,8),true,(25833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[2, 47, 67, 25, 73, 55, 45],⟨areaIndex (3,4,7),true,(123619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 15, 67, 68, 79, 64, 63],⟨areaIndex (1,2,7),true,(60017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[36, 11, 17, 61, 64, 55, 50],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[37, 47, 22, 13, 25, 57],⟨areaIndex (2,3,8),true,(25803/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[38, 48, 23, 14, 28, 9],⟨areaIndex (2,5,8),false,(554239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[10, 49, 54, 1, 29, 65],⟨areaIndex (1,5,8),true,(224073/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(224073/1000000)⟩, ⟨areaIndex (2,5,8),false,(554239/1000000)⟩, ⟨areaIndex (2,3,8),true,(25803/125000)⟩,
   ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (1,2,7),true,(60017/500000)⟩, ⟨areaIndex (3,4,7),true,(123619/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(25833/200000)⟩, ⟨areaIndex (0,8,9),false,(159961/250000)⟩, ⟨areaIndex (0,2,8),false,(642157/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[11, 50, 55, 2, 58, 52],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[38, 15, 57, 23, 10, 11],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[39, 1, 57, 8, 86, 20, 84],⟨areaIndex (0,1,8),true,(31493/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[40, 2, 58, 9, 12, 13],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 51, 57, 60, 62, 10],⟨areaIndex (2,4,7),true,(221/1600)⟩⟩, .regular ⟨.polynomial 26,[58, 24],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 81, 69],⟨areaIndex (0,1,4),true,(68693/200000)⟩⟩, .regular ⟨.polynomial 28,[11, 71, 2],⟨areaIndex (1,2,4),true,(351159/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 70, 61],⟨areaIndex (1,2,8),true,(153017/500000)⟩⟩, .regular ⟨.polynomial 30,[74, 73, 14],⟨areaIndex (1,3,4),true,(309619/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[73, 10, 9],⟨areaIndex (1,4,5),true,(10421/25000)⟩⟩, .regular ⟨.polynomial 32,[67, 14, 57],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (1,4,5),true,(10421/25000)⟩, ⟨areaIndex (1,3,4),true,(309619/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(153017/500000)⟩, ⟨areaIndex (1,2,4),true,(351159/1000000)⟩, ⟨areaIndex (0,1,4),true,(68693/200000)⟩,
   ⟨areaIndex (2,3,5),true,(139073/200000)⟩, ⟨areaIndex (2,4,7),true,(221/1600)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩,
   ⟨areaIndex (0,1,8),true,(31493/200000)⟩, ⟨areaIndex (3,4,7),false,(6843/25000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[11, 61, 59],⟨areaIndex (4,5,7),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 2,[97, 90, 95, 94, 26],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[98, 88, 7, 43, 57],⟨areaIndex (0,1,9),true,(27491/250000)⟩⟩, .regular ⟨.polynomial 5,[99, 73, 1, 7, 58],⟨areaIndex (1,2,5),true,(113647/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[100, 43, 97, 84, 57],⟨areaIndex (0,2,9),true,(47713/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 76, 85, 78, 29],⟨areaIndex (1,2,3),true,(35679/250000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 6, 77, 76, 29],⟨areaIndex (2,4,9),true,(27467/250000)⟩⟩, .regular ⟨.polynomial 10,[3, 69, 85, 74, 30],⟨areaIndex (1,5,8),true,(56283/250000)⟩⟩,
   .regular ⟨.polynomial 35,[85, 7, 84, 35, 18],⟨areaIndex (1,5,7),true,(192741/1000000)⟩⟩, .regular ⟨.polynomial 36,[99, 84, 96, 37, 17],⟨areaIndex (0,1,8),true,(41631/250000)⟩⟩,
   .regular ⟨.polynomial 37,[78, 85, 75, 11, 77, 86, 63],⟨areaIndex (5,7,8),true,(94553/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 96, 97, 76, 6, 72, 66],⟨areaIndex (7,8,9),true,(94869/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(94869/1000000)⟩, ⟨areaIndex (5,7,8),true,(94553/1000000)⟩, ⟨areaIndex (0,1,8),true,(41631/250000)⟩,
   ⟨areaIndex (1,5,7),true,(192741/1000000)⟩, ⟨areaIndex (1,5,8),true,(56283/250000)⟩, ⟨areaIndex (2,4,9),true,(27467/250000)⟩,
   ⟨areaIndex (1,2,3),true,(35679/250000)⟩, ⟨areaIndex (0,2,9),true,(47713/500000)⟩, ⟨areaIndex (1,2,5),true,(113647/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(27491/250000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (4,5,7),true,(285767/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[85, 1, 76, 77, 18, 73, 61],⟨areaIndex (3,7,8),true,(23967/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 100, 88],⟨areaIndex (0,1,4),true,(88131/250000)⟩⟩,
   .regular ⟨.polynomial 19,[91, 88, 1],⟨areaIndex (1,3,8),true,(70467/250000)⟩⟩, .regular ⟨.polynomial 38,[83, 80, 4],⟨areaIndex (2,5,8),true,(280553/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[78, 3, 5],⟨areaIndex (3,5,7),true,(283421/1000000)⟩⟩, .regular ⟨.polynomial 21,[28, 78, 6],⟨areaIndex (4,5,7),true,(7183/25000)⟩⟩,
   .regular ⟨.polynomial 22,[20],⟨areaIndex (0,1,4),false,(690381/1000000)⟩⟩, .regular ⟨.polynomial 39,[13],⟨areaIndex (1,2,5),true,(35679/250000)⟩⟩,
   .regular ⟨.polynomial 24,[26],⟨areaIndex (3,4,5),false,(60927/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[2, 96, 108, 11, 18, 75],⟨areaIndex (0,8,9),false,(628201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[3, 97, 109, 12, 79, 75],⟨areaIndex (1,2,8),false,(25551/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 98, 110, 13, 116, 27],⟨areaIndex (2,4,8),true,(140791/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(140791/1000000)⟩, ⟨areaIndex (1,2,8),false,(25551/40000)⟩, ⟨areaIndex (0,8,9),false,(628201/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(60927/200000)⟩, ⟨areaIndex (1,2,5),true,(35679/250000)⟩, ⟨areaIndex (0,1,4),false,(690381/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(7183/25000)⟩, ⟨areaIndex (3,5,7),true,(283421/1000000)⟩, ⟨areaIndex (2,5,8),true,(280553/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(70467/250000)⟩, ⟨areaIndex (0,1,4),true,(88131/250000)⟩, ⟨areaIndex (3,7,8),true,(23967/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 12, 108, 109, 120, 27, 104],⟨areaIndex (1,2,7),true,(124537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[2, 90, 99, 0, 27, 98, 88],⟨areaIndex (3,4,7),true,(128239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[78, 9, 17, 103, 106, 97, 26],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[79, 89, 19, 12, 21, 33],⟨areaIndex (2,3,8),true,(211351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[80, 90, 20, 13, 8, 51],⟨areaIndex (2,5,8),false,(68777/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[52, 91, 13, 1, 9, 107],⟨areaIndex (1,5,8),true,(229301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[53, 92, 14, 2, 100, 94],⟨areaIndex (4,5,8),true,(49963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[80, 13, 99, 38, 52, 10],⟨areaIndex (3,4,7),false,(136753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[81, 1, 16, 8, 128, 18, 126],⟨areaIndex (0,1,8),true,(17559/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 22, 98, 101, 103, 9],⟨areaIndex (2,4,7),true,(1411/10000)⟩⟩,
   .regular ⟨.polynomial 40,[95, 22],⟨areaIndex (0,4,9),true,(694719/1000000)⟩⟩, .regular ⟨.polynomial 41,[109, 24],⟨areaIndex (1,3,5),true,(694403/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(694403/1000000)⟩, ⟨areaIndex (0,4,9),true,(694719/1000000)⟩, ⟨areaIndex (2,4,7),true,(1411/10000)⟩,
   ⟨areaIndex (0,1,8),true,(17559/100000)⟩, ⟨areaIndex (3,4,7),false,(136753/500000)⟩, ⟨areaIndex (4,5,8),true,(49963/500000)⟩,
   ⟨areaIndex (1,5,8),true,(229301/1000000)⟩, ⟨areaIndex (2,5,8),false,(68777/125000)⟩, ⟨areaIndex (2,3,8),true,(211351/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(11211/100000)⟩, ⟨areaIndex (3,4,7),true,(128239/1000000)⟩, ⟨areaIndex (1,2,7),true,(124537/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[101, 23],⟨areaIndex (2,3,5),true,(347859/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 124, 112],⟨areaIndex (0,1,4),true,(36159/100000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 114, 4],⟨areaIndex (1,2,4),true,(358637/1000000)⟩⟩, .regular ⟨.polynomial 29,[14, 113, 104],⟨areaIndex (1,2,8),true,(310537/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[117, 116, 14],⟨areaIndex (1,3,4),true,(314239/1000000)⟩⟩, .regular ⟨.polynomial 31,[116, 11, 10],⟨areaIndex (1,4,5),true,(422227/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[110, 15, 100],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩, .regular ⟨.polynomial 33,[12, 104, 32],⟨areaIndex (4,5,7),true,(287479/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[140, 9, 6, 39, 99],⟨areaIndex (0,1,9),true,(28107/250000)⟩⟩, .regular ⟨.polynomial 6,[141, 38, 138, 125, 98],⟨areaIndex (0,2,9),true,(48177/500000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 117, 126, 119, 70],⟨areaIndex (1,2,3),true,(36247/250000)⟩⟩, .regular ⟨.polynomial 8,[120, 4, 118, 117, 70],⟨areaIndex (2,4,9),true,(55041/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(55041/500000)⟩, ⟨areaIndex (1,2,3),true,(36247/250000)⟩, ⟨areaIndex (0,2,9),true,(48177/500000)⟩,
   ⟨areaIndex (0,1,9),true,(28107/250000)⟩, ⟨areaIndex (4,5,7),true,(287479/1000000)⟩, ⟨areaIndex (2,5,9),true,(29811/100000)⟩,
   ⟨areaIndex (1,4,5),true,(422227/1000000)⟩, ⟨areaIndex (1,3,4),true,(314239/1000000)⟩, ⟨areaIndex (1,2,8),true,(310537/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(358637/1000000)⟩, ⟨areaIndex (0,1,4),true,(36159/100000)⟩, ⟨areaIndex (2,3,5),true,(347859/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[28, 110, 12, 32, 71],⟨areaIndex (1,5,8),true,(114713/500000)⟩⟩, .regular ⟨.polynomial 35,[126, 5, 125, 32, 17],⟨areaIndex (1,5,7),true,(97061/500000)⟩⟩,
   .regular ⟨.polynomial 37,[118, 125, 115, 8, 34, 126, 103],⟨areaIndex (5,7,8),true,(19077/200000)⟩⟩, .regular ⟨.polynomial 15,[3, 136, 16, 116, 5, 112, 106],⟨areaIndex (7,8,9),true,(19013/200000)⟩⟩,
   .regular ⟨.polynomial 16,[125, 1, 116, 117, 15, 113, 101],⟨areaIndex (3,7,8),true,(96017/1000000)⟩⟩, .regular ⟨.polynomial 19,[130, 127, 0],⟨areaIndex (1,3,8),true,(282017/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[122, 119, 3],⟨areaIndex (2,5,8),true,(56277/200000)⟩⟩, .regular ⟨.polynomial 20,[117, 2, 4],⟨areaIndex (3,5,7),true,(142201/500000)⟩⟩,
   .regular ⟨.polynomial 21,[25, 117, 5],⟨areaIndex (4,5,7),true,(288311/1000000)⟩⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (0,1,4),false,(685761/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11],⟨areaIndex (1,2,5),true,(36247/250000)⟩⟩, .regular ⟨.polynomial 24,[22],⟨areaIndex (3,4,5),false,(152141/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(152141/500000)⟩, ⟨areaIndex (1,2,5),true,(36247/250000)⟩, ⟨areaIndex (0,1,4),false,(685761/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(288311/1000000)⟩, ⟨areaIndex (3,5,7),true,(142201/500000)⟩, ⟨areaIndex (2,5,8),true,(56277/200000)⟩,
   ⟨areaIndex (1,3,8),true,(282017/1000000)⟩, ⟨areaIndex (3,7,8),true,(96017/1000000)⟩, ⟨areaIndex (7,8,9),true,(19013/200000)⟩,
   ⟨areaIndex (5,7,8),true,(19077/200000)⟩, ⟨areaIndex (1,5,7),true,(97061/500000)⟩, ⟨areaIndex (1,5,8),true,(114713/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[2, 135, 147, 27, 15, 114],⟨areaIndex (0,8,9),false,(62617/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[3, 136, 148, 28, 118, 114],⟨areaIndex (1,2,8),false,(637851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 137, 149, 29, 155, 23],⟨areaIndex (2,4,8),true,(71377/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 11, 147, 148, 159, 23, 143],⟨areaIndex (1,2,7),true,(125309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[2, 129, 138, 0, 23, 137, 127],⟨areaIndex (3,4,7),true,(128963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[117, 9, 15, 142, 145, 136, 22],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[118, 128, 17, 12, 19, 29],⟨areaIndex (2,3,8),true,(211769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[119, 129, 18, 13, 8, 90],⟨areaIndex (2,5,8),false,(274933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[91, 130, 13, 1, 9, 32],⟨areaIndex (1,5,8),true,(28787/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[92, 131, 14, 2, 139, 133],⟨areaIndex (4,5,8),true,(100011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[119, 13, 138, 36, 91, 10],⟨areaIndex (3,4,7),false,(54689/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[120, 1, 16, 8, 167, 33, 165],⟨areaIndex (0,1,8),true,(178729/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(178729/1000000)⟩, ⟨areaIndex (3,4,7),false,(54689/200000)⟩, ⟨areaIndex (4,5,8),true,(100011/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(28787/125000)⟩, ⟨areaIndex (2,5,8),false,(274933/500000)⟩, ⟨areaIndex (2,3,8),true,(211769/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14033/125000)⟩, ⟨areaIndex (3,4,7),true,(128963/1000000)⟩, ⟨areaIndex (1,2,7),true,(125309/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(71377/500000)⟩, ⟨areaIndex (1,2,8),false,(637851/1000000)⟩, ⟨areaIndex (0,8,9),false,(62617/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 21, 137, 140, 142, 9],⟨areaIndex (2,4,7),true,(141521/1000000)⟩⟩, .regular ⟨.polynomial 40,[134, 21],⟨areaIndex (0,4,9),true,(138983/200000)⟩⟩,
   .regular ⟨.polynomial 41,[148, 23],⟨areaIndex (1,3,5),true,(139047/200000)⟩⟩, .regular ⟨.polynomial 26,[140, 22],⟨areaIndex (2,3,5),true,(695867/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 163, 151],⟨areaIndex (0,1,4),true,(364729/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 153, 4],⟨areaIndex (1,2,4),true,(35983/100000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 152, 143],⟨areaIndex (1,2,8),true,(311309/1000000)⟩⟩, .regular ⟨.polynomial 30,[156, 155, 14],⟨areaIndex (1,3,4),true,(314963/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[155, 11, 10],⟨areaIndex (1,4,5),true,(423307/1000000)⟩⟩, .regular ⟨.polynomial 32,[149, 15, 139],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 143, 31],⟨areaIndex (4,5,7),true,(72099/250000)⟩⟩, .regular ⟨.polynomial 3,[179, 9, 6, 37, 138],⟨areaIndex (0,1,9),true,(28293/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(28293/250000)⟩, ⟨areaIndex (4,5,7),true,(72099/250000)⟩, ⟨areaIndex (2,5,9),true,(37283/125000)⟩,
   ⟨areaIndex (1,4,5),true,(423307/1000000)⟩, ⟨areaIndex (1,3,4),true,(314963/1000000)⟩, ⟨areaIndex (1,2,8),true,(311309/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(35983/100000)⟩, ⟨areaIndex (0,1,4),true,(364729/1000000)⟩, ⟨areaIndex (2,3,5),true,(695867/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(139047/200000)⟩, ⟨areaIndex (0,4,9),true,(138983/200000)⟩, ⟨areaIndex (2,4,7),true,(141521/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 6,[180, 36, 177, 164, 137],⟨areaIndex (0,2,9),true,(4819/50000)⟩⟩, .regular ⟨.polynomial 34,[7, 156, 165, 158, 109],⟨areaIndex (1,2,3),true,(145351/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[159, 4, 157, 156, 109],⟨areaIndex (2,4,9),true,(55051/500000)⟩⟩, .regular ⟨.polynomial 10,[28, 149, 12, 32, 110],⟨areaIndex (1,5,8),true,(115277/500000)⟩⟩,
   .regular ⟨.polynomial 35,[165, 5, 164, 32, 17],⟨areaIndex (1,5,7),true,(194811/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 164, 151, 11, 34, 9, 140],⟨areaIndex (2,3,8),true,(211899/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[158, 165, 155, 9, 35, 166, 143],⟨areaIndex (5,7,8),true,(47807/500000)⟩⟩, .regular ⟨.polynomial 15,[4, 176, 17, 156, 6, 152, 146],⟨areaIndex (7,8,9),true,(9509/100000)⟩⟩,
   .regular ⟨.polynomial 16,[165, 1, 156, 157, 16, 153, 141],⟨areaIndex (3,7,8),true,(96063/1000000)⟩⟩, .regular ⟨.polynomial 19,[170, 167, 0],⟨areaIndex (1,3,8),true,(282063/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[162, 159, 3],⟨areaIndex (2,5,8),true,(140807/500000)⟩⟩, .regular ⟨.polynomial 20,[157, 2, 4],⟨areaIndex (3,5,7),true,(284677/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(284677/1000000)⟩, ⟨areaIndex (2,5,8),true,(140807/500000)⟩, ⟨areaIndex (1,3,8),true,(282063/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(96063/1000000)⟩, ⟨areaIndex (7,8,9),true,(9509/100000)⟩, ⟨areaIndex (5,7,8),true,(47807/500000)⟩,
   ⟨areaIndex (2,3,8),true,(211899/1000000)⟩, ⟨areaIndex (1,5,7),true,(194811/1000000)⟩, ⟨areaIndex (1,5,8),true,(115277/500000)⟩,
   ⟨areaIndex (2,4,9),true,(55051/500000)⟩, ⟨areaIndex (1,2,3),true,(145351/1000000)⟩, ⟨areaIndex (0,2,9),true,(4819/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[16],⟨areaIndex (0,1,4),false,(685037/1000000)⟩⟩, .regular ⟨.polynomial 39,[11],⟨areaIndex (1,2,5),true,(145351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 173, 185, 26, 14, 152],⟨areaIndex (0,8,9),false,(3129/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[2, 174, 186, 27, 156, 152],⟨areaIndex (1,2,8),false,(127541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 175, 187, 28, 193, 22],⟨areaIndex (2,4,8),true,(143067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 9, 185, 186, 197, 22, 181],⟨areaIndex (1,2,7),true,(62721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[2, 167, 176, 0, 22, 175, 165],⟨areaIndex (3,4,7),true,(129077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[155, 7, 14, 180, 183, 174, 21],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[156, 166, 16, 10, 6, 127],⟨areaIndex (2,5,8),false,(549789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[128, 167, 10, 15, 7, 30],⟨areaIndex (1,5,8),true,(115383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[129, 168, 11, 16, 176, 170],⟨areaIndex (4,5,8),true,(20007/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[156, 0, 12, 6, 203, 30, 201],⟨areaIndex (0,1,8),true,(89901/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(89901/500000)⟩, ⟨areaIndex (4,5,8),true,(20007/200000)⟩, ⟨areaIndex (1,5,8),true,(115383/500000)⟩,
   ⟨areaIndex (2,5,8),false,(549789/1000000)⟩, ⟨areaIndex (2,7,9),true,(112279/1000000)⟩, ⟨areaIndex (3,4,7),true,(129077/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(62721/500000)⟩, ⟨areaIndex (2,4,8),true,(143067/1000000)⟩, ⟨areaIndex (1,2,8),false,(127541/200000)⟩,
   ⟨areaIndex (0,8,9),false,(3129/5000)⟩, ⟨areaIndex (1,2,5),true,(145351/1000000)⟩, ⟨areaIndex (0,1,4),false,(685037/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 17, 173, 176, 178, 7],⟨areaIndex (2,4,7),true,(70797/500000)⟩⟩, .regular ⟨.polynomial 40,[170, 17],⟨areaIndex (0,4,9),true,(34747/50000)⟩⟩,
   .regular ⟨.polynomial 41,[184, 19],⟨areaIndex (1,3,5),true,(86933/125000)⟩⟩, .regular ⟨.polynomial 26,[176, 18],⟨areaIndex (2,3,5),true,(695913/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 199, 187],⟨areaIndex (0,1,4),true,(182901/500000)⟩⟩, .regular ⟨.polynomial 28,[11, 189, 4],⟨areaIndex (1,2,4),true,(90009/250000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 188, 179],⟨areaIndex (1,2,8),true,(155721/500000)⟩⟩, .regular ⟨.polynomial 30,[192, 191, 12],⟨areaIndex (1,3,4),true,(315077/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[191, 10, 9],⟨areaIndex (1,4,5),true,(423801/1000000)⟩⟩, .regular ⟨.polynomial 32,[185, 13, 175],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[214, 8, 5, 33, 173],⟨areaIndex (0,1,9),true,(113303/1000000)⟩⟩, .regular ⟨.polynomial 6,[215, 32, 212, 199, 172],⟨areaIndex (0,2,9),true,(48191/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(48191/500000)⟩, ⟨areaIndex (0,1,9),true,(113303/1000000)⟩, ⟨areaIndex (2,5,9),true,(298279/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(423801/1000000)⟩, ⟨areaIndex (1,3,4),true,(315077/1000000)⟩, ⟨areaIndex (1,2,8),true,(155721/500000)⟩,
   ⟨areaIndex (1,2,4),true,(90009/250000)⟩, ⟨areaIndex (0,1,4),true,(182901/500000)⟩, ⟨areaIndex (2,3,5),true,(695913/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(86933/125000)⟩, ⟨areaIndex (0,4,9),true,(34747/50000)⟩, ⟨areaIndex (2,4,7),true,(70797/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[6, 191, 200, 193, 144],⟨areaIndex (1,2,3),true,(72707/500000)⟩⟩, .regular ⟨.polynomial 8,[194, 3, 192, 191, 144],⟨areaIndex (2,4,9),true,(13763/125000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 184, 11, 27, 145],⟨areaIndex (1,5,8),true,(230837/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 198, 185, 9, 28, 7, 174],⟨areaIndex (2,3,8),true,(53011/250000)⟩⟩,
   .regular ⟨.polynomial 37,[192, 199, 189, 7, 29, 200, 177],⟨areaIndex (5,7,8),true,(957/10000)⟩⟩, .regular ⟨.polynomial 15,[3, 210, 15, 190, 5, 186, 180],⟨areaIndex (7,8,9),true,(95093/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[199, 1, 190, 191, 14, 187, 175],⟨areaIndex (3,7,8),true,(1201/12500)⟩⟩, .regular ⟨.polynomial 19,[204, 201, 0],⟨areaIndex (1,3,8),true,(1763/6250)⟩⟩,
   .regular ⟨.polynomial 38,[196, 193, 3],⟨areaIndex (2,5,8),true,(2817/10000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (0,1,4),false,(684923/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9],⟨areaIndex (1,2,5),true,(72707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 206, 218, 23, 12, 185],⟨areaIndex (0,8,9),false,(31287/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(31287/50000)⟩, ⟨areaIndex (1,2,5),true,(72707/500000)⟩, ⟨areaIndex (0,1,4),false,(684923/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(2817/10000)⟩, ⟨areaIndex (1,3,8),true,(1763/6250)⟩, ⟨areaIndex (3,7,8),true,(1201/12500)⟩,
   ⟨areaIndex (7,8,9),true,(95093/1000000)⟩, ⟨areaIndex (5,7,8),true,(957/10000)⟩, ⟨areaIndex (2,3,8),true,(53011/250000)⟩,
   ⟨areaIndex (1,5,8),true,(230837/1000000)⟩, ⟨areaIndex (2,4,9),true,(13763/125000)⟩, ⟨areaIndex (1,2,3),true,(72707/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[2, 207, 219, 24, 189, 185],⟨areaIndex (1,2,8),false,(318841/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 208, 220, 25, 226, 19],⟨areaIndex (2,4,8),true,(71559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 8, 218, 219, 230, 19, 214],⟨areaIndex (1,2,7),true,(25093/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[2, 200, 209, 0, 19, 208, 198],⟨areaIndex (3,4,7),true,(25819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[188, 198, 13, 8, 5, 159],⟨areaIndex (2,5,8),false,(68721/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[160, 199, 8, 13, 6, 26],⟨areaIndex (1,5,8),true,(23091/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[161, 200, 9, 14, 208, 202],⟨areaIndex (4,5,8),true,(25011/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[188, 0, 10, 5, 235, 26, 233],⟨areaIndex (0,1,8),true,(180171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 15, 205, 208, 210, 6],⟨areaIndex (2,4,7),true,(17701/125000)⟩⟩, .regular ⟨.polynomial 40,[202, 15],⟨areaIndex (0,4,9),true,(694943/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[216, 17],⟨areaIndex (1,3,5),true,(13911/20000)⟩⟩, .regular ⟨.polynomial 26,[208, 16],⟨areaIndex (2,3,5),true,(69593/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(69593/100000)⟩, ⟨areaIndex (1,3,5),true,(13911/20000)⟩, ⟨areaIndex (0,4,9),true,(694943/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(17701/125000)⟩, ⟨areaIndex (0,1,8),true,(180171/1000000)⟩, ⟨areaIndex (4,5,8),true,(25011/250000)⟩,
   ⟨areaIndex (1,5,8),true,(23091/100000)⟩, ⟨areaIndex (2,5,8),false,(68721/125000)⟩, ⟨areaIndex (3,4,7),true,(25819/200000)⟩,
   ⟨areaIndex (1,2,7),true,(25093/200000)⟩, ⟨areaIndex (2,4,8),true,(71559/500000)⟩, ⟨areaIndex (1,2,8),false,(318841/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[4, 231, 219],⟨areaIndex (0,1,4),true,(366171/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 221, 4],⟨areaIndex (1,2,4),true,(360073/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 220, 211],⟨areaIndex (1,2,8),true,(62293/200000)⟩⟩, .regular ⟨.polynomial 30,[224, 223, 11],⟨areaIndex (1,3,4),true,(63019/200000)⟩⟩,
   .regular ⟨.polynomial 31,[223, 10, 9],⟨areaIndex (1,4,5),true,(211977/500000)⟩⟩, .regular ⟨.polynomial 3,[245, 7, 4, 29, 204],⟨areaIndex (0,1,9),true,(1771/15625)⟩⟩,
   .regular ⟨.polynomial 34,[4, 221, 230, 223, 174],⟨areaIndex (1,2,3),true,(5817/40000)⟩⟩, .regular ⟨.polynomial 10,[20, 213, 8, 22, 174],⟨areaIndex (1,5,8),true,(230937/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 227, 214, 6, 23, 4, 203],⟨areaIndex (2,3,8),true,(106043/500000)⟩⟩, .regular ⟨.polynomial 37,[221, 228, 218, 4, 24, 229, 206],⟨areaIndex (5,7,8),true,(95729/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[32, 239, 12, 219, 34, 215, 209],⟨areaIndex (7,8,9),true,(47547/500000)⟩⟩, .regular ⟨.polynomial 16,[228, 1, 219, 220, 11, 216, 204],⟨areaIndex (3,7,8),true,(19217/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(19217/200000)⟩, ⟨areaIndex (7,8,9),true,(47547/500000)⟩, ⟨areaIndex (5,7,8),true,(95729/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(106043/500000)⟩, ⟨areaIndex (1,5,8),true,(230937/1000000)⟩, ⟨areaIndex (1,2,3),true,(5817/40000)⟩,
   ⟨areaIndex (0,1,9),true,(1771/15625)⟩, ⟨areaIndex (1,4,5),true,(211977/500000)⟩, ⟨areaIndex (1,3,4),true,(63019/200000)⟩,
   ⟨areaIndex (1,2,8),true,(62293/200000)⟩, ⟨areaIndex (1,2,4),true,(360073/1000000)⟩, ⟨areaIndex (0,1,4),true,(366171/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 19,[233, 230, 0],⟨areaIndex (1,3,8),true,(56417/200000)⟩⟩, .regular ⟨.polynomial 38,[225, 222, 3],⟨areaIndex (2,5,8),true,(281729/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10],⟨areaIndex (0,1,4),false,(136981/200000)⟩⟩, .regular ⟨.polynomial 39,[8],⟨areaIndex (1,2,5),true,(5817/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 235, 247, 20, 10, 214],⟨areaIndex (0,8,9),false,(9777/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[2, 236, 248, 21, 218, 214],⟨areaIndex (1,2,8),false,(637679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 237, 249, 22, 255, 16],⟨areaIndex (2,4,8),true,(143127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 8, 247, 248, 259, 16, 243],⟨areaIndex (1,2,7),true,(125469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[2, 229, 238, 0, 16, 237, 227],⟨areaIndex (3,4,7),true,(64549/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[217, 227, 13, 8, 5, 188],⟨areaIndex (2,5,8),false,(274881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[189, 228, 8, 13, 6, 23],⟨areaIndex (1,5,8),true,(2887/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[190, 229, 9, 14, 237, 231],⟨areaIndex (4,5,8),true,(100047/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(100047/1000000)⟩, ⟨areaIndex (1,5,8),true,(2887/12500)⟩, ⟨areaIndex (2,5,8),false,(274881/500000)⟩,
   ⟨areaIndex (3,4,7),true,(64549/500000)⟩, ⟨areaIndex (1,2,7),true,(125469/1000000)⟩, ⟨areaIndex (2,4,8),true,(143127/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(637679/1000000)⟩, ⟨areaIndex (0,8,9),false,(9777/15625)⟩, ⟨areaIndex (1,2,5),true,(5817/40000)⟩,
   ⟨areaIndex (0,1,4),false,(136981/200000)⟩, ⟨areaIndex (2,5,8),true,(281729/1000000)⟩, ⟨areaIndex (1,3,8),true,(56417/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[217, 0, 10, 5, 264, 23, 262],⟨areaIndex (0,1,8),true,(90149/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 15, 234, 237, 239, 6],⟨areaIndex (2,4,7),true,(141611/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[231, 15],⟨areaIndex (0,4,9),true,(21717/31250)⟩⟩, .regular ⟨.polynomial 41,[245, 17],⟨areaIndex (1,3,5),true,(695579/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[237, 16],⟨areaIndex (2,3,5),true,(139187/200000)⟩⟩, .regular ⟨.polynomial 27,[4, 260, 248],⟨areaIndex (0,1,4),true,(183149/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 250, 4],⟨areaIndex (1,2,4),true,(4501/12500)⟩⟩, .regular ⟨.polynomial 29,[11, 249, 240],⟨areaIndex (1,2,8),true,(311469/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[253, 252, 11],⟨areaIndex (1,3,4),true,(157549/500000)⟩⟩, .regular ⟨.polynomial 31,[252, 10, 9],⟨areaIndex (1,4,5),true,(424007/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[274, 7, 4, 58, 233],⟨areaIndex (0,1,9),true,(56679/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 250, 259, 252, 203],⟨areaIndex (1,2,3),true,(145427/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(145427/1000000)⟩, ⟨areaIndex (0,1,9),true,(56679/500000)⟩, ⟨areaIndex (1,4,5),true,(424007/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(157549/500000)⟩, ⟨areaIndex (1,2,8),true,(311469/1000000)⟩, ⟨areaIndex (1,2,4),true,(4501/12500)⟩,
   ⟨areaIndex (0,1,4),true,(183149/500000)⟩, ⟨areaIndex (2,3,5),true,(139187/200000)⟩, ⟨areaIndex (1,3,5),true,(695579/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(21717/31250)⟩, ⟨areaIndex (2,4,7),true,(141611/1000000)⟩, ⟨areaIndex (0,1,8),true,(90149/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 10,[20, 242, 8, 22, 203],⟨areaIndex (1,5,8),true,(230969/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 256, 243, 6, 23, 4, 232],⟨areaIndex (2,3,8),true,(212099/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[250, 257, 247, 4, 24, 258, 235],⟨areaIndex (5,7,8),true,(95739/1000000)⟩⟩, .regular ⟨.polynomial 16,[256, 0, 247, 248, 10, 244, 232],⟨areaIndex (3,7,8),true,(96087/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[261, 258, 0],⟨areaIndex (1,3,8),true,(282087/1000000)⟩⟩, .regular ⟨.polynomial 38,[253, 250, 2],⟨areaIndex (2,5,8),true,(281739/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9],⟨areaIndex (0,1,4),false,(342451/500000)⟩⟩, .regular ⟨.polynomial 39,[7],⟨areaIndex (1,2,5),true,(145427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 263, 275, 19, 9, 242],⟨areaIndex (0,8,9),false,(25029/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 264, 276, 20, 282, 14],⟨areaIndex (2,4,8),true,(143129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 35, 274, 275, 286, 14, 270],⟨areaIndex (1,2,7),true,(12547/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[243, 253, 10, 6, 3, 214],⟨areaIndex (2,5,8),false,(1718/3125)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(1718/3125)⟩, ⟨areaIndex (1,2,7),true,(12547/100000)⟩, ⟨areaIndex (2,4,8),true,(143129/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(25029/40000)⟩, ⟨areaIndex (1,2,5),true,(145427/1000000)⟩, ⟨areaIndex (0,1,4),false,(342451/500000)⟩,
   ⟨areaIndex (2,5,8),true,(281739/1000000)⟩, ⟨areaIndex (1,3,8),true,(282087/1000000)⟩, ⟨areaIndex (3,7,8),true,(96087/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(95739/1000000)⟩, ⟨areaIndex (2,3,8),true,(212099/1000000)⟩, ⟨areaIndex (1,5,8),true,(230969/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[215, 254, 6, 10, 4, 20],⟨areaIndex (1,5,8),true,(230977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[216, 255, 7, 11, 263, 257],⟨areaIndex (4,5,8),true,(6253/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 11, 259, 262, 264, 4],⟨areaIndex (2,4,7),true,(35403/250000)⟩⟩, .regular ⟨.polynomial 41,[269, 12],⟨areaIndex (1,3,5),true,(695589/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[261, 12],⟨areaIndex (2,3,5),true,(695937/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 273, 2],⟨areaIndex (1,2,4),true,(180041/500000)⟩⟩,
   .regular ⟨.polynomial 31,[273, 5, 4],⟨areaIndex (1,4,5),true,(16961/40000)⟩⟩, .regular ⟨.polynomial 42,[2, 274, 261, 1, 13, 22, 250],⟨areaIndex (2,3,8),true,(212103/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[268, 275, 265, 1, 14, 276, 253],⟨areaIndex (5,7,8),true,(47871/500000)⟩⟩, .regular ⟨.polynomial 38,[269, 266, 0],⟨areaIndex (2,5,8),true,(140871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[225, 264, 0, 2, 14, 6],⟨areaIndex (1,5,8),true,(115491/500000)⟩⟩, .regular ⟨.polynomial 31,[278, 0, 9],⟨areaIndex (1,4,5),true,(42403/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(42403/100000)⟩, ⟨areaIndex (1,5,8),true,(115491/500000)⟩, ⟨areaIndex (2,5,8),true,(140871/500000)⟩,
   ⟨areaIndex (5,7,8),true,(47871/500000)⟩, ⟨areaIndex (2,3,8),true,(212103/1000000)⟩, ⟨areaIndex (1,4,5),true,(16961/40000)⟩,
   ⟨areaIndex (1,2,4),true,(180041/500000)⟩, ⟨areaIndex (2,3,5),true,(695937/1000000)⟩, ⟨areaIndex (1,3,5),true,(695589/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(35403/250000)⟩, ⟨areaIndex (4,5,8),true,(6253/62500)⟩, ⟨areaIndex (1,5,8),true,(230977/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[272, 279, 269, 0, 2, 280, 257],⟨areaIndex (5,7,8),true,(95743/1000000)⟩⟩, .regular ⟨.polynomial 41,[279, 0],⟨areaIndex (1,3,5),true,(695593/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(695593/1000000)⟩, ⟨areaIndex (5,7,8),true,(95743/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(21717/31250)⟩, ⟨areaIndex (1,2,4),true,(180041/500000)⟩, ⟨areaIndex (1,3,5),true,(695593/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(143129/1000000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmppStage1
