module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(344603/500000)), ((105659/1000000),(299233/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(299233/1000000)), ((86121/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((153741/500000),(907/1000)), ((119811/1000000),(667053/1000000)), ((121787/500000),(893993/1000000)), ((120971/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(286891177123/500000000000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(299233/1000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(213108822877/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (286891177123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (213108822877/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94218092377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 3 8 0 1 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def terms9 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (0,8,9) 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .fan (1,2,3) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 5 0 2 3 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 8 0 2 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 8 1 2 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 8 1 2 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,4,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 7 1 2 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,4,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 1 7 2 3 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 7 0 1 3 4

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 8 1 2 3 4

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   clause9_holds S hs,
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 24, 21],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 1,[2, 21, 16],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 21, 26, 22, 0],⟨areaIndex (2,4,7),true,(107071/1000000)⟩⟩, .regular ⟨.polynomial 3,[33, 17, 32, 18, 3],⟨areaIndex (1,3,8),true,(22833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 21, 39, 34, 12],⟨areaIndex (1,4,5),true,(111497/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 22, 40, 30, 13],⟨areaIndex (2,4,5),true,(137961/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 16, 3, 21, 5],⟨areaIndex (2,4,8),true,(21797/200000)⟩⟩, .regular ⟨.polynomial 7,[48, 24, 42, 36, 10],⟨areaIndex (0,3,5),true,(219177/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 22, 43, 4, 49, 23, 11],⟨areaIndex (0,3,8),true,(118513/1000000)⟩⟩, .regular ⟨.polynomial 9,[41],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 10,[27],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 11,[36],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(118513/1000000)⟩, ⟨areaIndex (0,3,5),true,(219177/1000000)⟩, ⟨areaIndex (2,4,8),true,(21797/200000)⟩,
   ⟨areaIndex (2,4,5),true,(137961/1000000)⟩, ⟨areaIndex (1,4,5),true,(111497/1000000)⟩, ⟨areaIndex (1,3,8),true,(22833/125000)⟩,
   ⟨areaIndex (2,4,7),true,(107071/1000000)⟩, ⟨areaIndex (2,3,8),false,(170893/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[6],⟨areaIndex (2,3,4),false,(862039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[20, 25, 47, 49, 57, 45, 44],⟨areaIndex (1,2,7),true,(57487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[18, 26, 40, 42, 54, 5, 47],⟨areaIndex (0,7,8),true,(6047/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 31, 12, 39, 2],⟨areaIndex (3,4,7),false,(41373/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[3, 31, 9, 39, 60, 59, 58],⟨areaIndex (0,1,8),true,(52221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 32, 10, 40, 4],⟨areaIndex (2,3,8),false,(330027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 31, 37, 42, 62, 61, 1],⟨areaIndex (0,1,7),true,(51399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 32, 38, 43, 44, 12],⟨areaIndex (2,4,7),true,(56569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[4, 30, 33, 35, 63, 62, 1],⟨areaIndex (0,1,8),true,(21997/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[5, 31, 34, 36, 46, 1],⟨areaIndex (2,4,8),true,(56697/500000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 56, 31],⟨areaIndex (0,8,9),true,(15347/50000)⟩⟩, .regular ⟨.polynomial 13,[9, 51, 47],⟨areaIndex (1,2,3),true,(150487/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(150487/500000)⟩, ⟨areaIndex (0,8,9),true,(15347/50000)⟩, ⟨areaIndex (2,4,8),true,(56697/500000)⟩,
   ⟨areaIndex (0,1,8),true,(21997/200000)⟩, ⟨areaIndex (2,4,7),true,(56569/500000)⟩, ⟨areaIndex (0,1,7),true,(51399/500000)⟩,
   ⟨areaIndex (2,3,8),false,(330027/500000)⟩, ⟨areaIndex (0,1,8),true,(52221/500000)⟩, ⟨areaIndex (3,4,7),false,(41373/62500)⟩,
   ⟨areaIndex (0,7,8),true,(6047/50000)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩, ⟨areaIndex (2,3,4),false,(862039/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 0,[11, 48, 4],⟨areaIndex (3,4,7),false,(655901/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 3, 40],⟨areaIndex (2,3,8),false,(131129/200000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 20, 16, 51, 15],⟨areaIndex (1,2,4),true,(163071/500000)⟩⟩, .regular ⟨.polynomial 2,[52, 46, 51, 5, 1],⟨areaIndex (2,4,7),true,(28631/250000)⟩⟩,
   .regular ⟨.polynomial 15,[67, 45, 20, 53, 17],⟨areaIndex (0,3,4),true,(318931/1000000)⟩⟩, .regular ⟨.polynomial 16,[34, 18, 5, 46, 54],⟨areaIndex (1,3,5),false,(808139/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[72, 55, 1, 3, 35],⟨areaIndex (0,2,4),true,(39659/200000)⟩⟩, .regular ⟨.polynomial 5,[0, 48, 66, 56, 19],⟨areaIndex (0,3,4),true,(391719/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 49, 27, 57, 37],⟨areaIndex (2,4,5),true,(23533/125000)⟩⟩, .regular ⟨.polynomial 18,[38, 21, 6, 50, 58],⟨areaIndex (1,4,5),false,(263221/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 44, 6, 49, 9],⟨areaIndex (2,4,8),true,(1433/12500)⟩⟩, .regular ⟨.polynomial 19,[76, 2, 70, 25, 1],⟨areaIndex (0,2,5),true,(165091/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(165091/1000000)⟩, ⟨areaIndex (2,4,8),true,(1433/12500)⟩, ⟨areaIndex (1,4,5),false,(263221/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(23533/125000)⟩, ⟨areaIndex (0,3,4),true,(391719/1000000)⟩, ⟨areaIndex (0,2,4),true,(39659/200000)⟩,
   ⟨areaIndex (1,3,5),false,(808139/1000000)⟩, ⟨areaIndex (0,3,4),true,(318931/1000000)⟩, ⟨areaIndex (2,4,7),true,(28631/250000)⟩,
   ⟨areaIndex (1,2,4),true,(163071/500000)⟩, ⟨areaIndex (2,3,8),false,(131129/200000)⟩, ⟨areaIndex (3,4,7),false,(655901/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[75, 31, 61, 77, 4, 26, 6],⟨areaIndex (0,2,4),true,(126797/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 51, 72, 60, 1, 52, 25],⟨areaIndex (0,3,8),true,(212041/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 52, 33, 61, 28, 53, 26],⟨areaIndex (1,3,8),true,(142787/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 50, 68, 4, 29, 54, 28],⟨areaIndex (1,4,8),true,(71289/500000)⟩⟩,
   .regular ⟨.polynomial 9,[16],⟨areaIndex (1,2,5),true,(150487/500000)⟩⟩, .regular ⟨.polynomial 11,[8],⟨areaIndex (2,3,4),false,(101467/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[49, 54, 76, 78, 86, 18, 73],⟨areaIndex (1,2,7),true,(11757/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[48, 58, 3, 4, 71, 59],⟨areaIndex (3,7,8),true,(49379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[48, 56, 70, 72, 23, 6, 21],⟨areaIndex (0,7,8),true,(37371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 61, 17, 69, 3],⟨areaIndex (3,4,7),false,(151053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[4, 61, 11, 69, 83, 53, 52],⟨areaIndex (0,8,9),false,(755557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[5, 62, 12, 70, 78, 51, 49],⟨areaIndex (1,8,9),false,(754343/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(754343/1000000)⟩, ⟨areaIndex (0,8,9),false,(755557/1000000)⟩, ⟨areaIndex (3,4,7),false,(151053/250000)⟩,
   ⟨areaIndex (0,7,8),true,(37371/250000)⟩, ⟨areaIndex (3,7,8),true,(49379/500000)⟩, ⟨areaIndex (1,2,7),true,(11757/100000)⟩,
   ⟨areaIndex (2,3,4),false,(101467/125000)⟩, ⟨areaIndex (1,2,5),true,(150487/500000)⟩, ⟨areaIndex (1,4,8),true,(71289/500000)⟩,
   ⟨areaIndex (1,3,8),true,(142787/500000)⟩, ⟨areaIndex (0,3,8),true,(212041/1000000)⟩, ⟨areaIndex (0,2,4),true,(126797/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 63, 13, 71, 6],⟨areaIndex (2,3,8),false,(9439/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 5, 68, 73, 93, 92, 28],⟨areaIndex (0,1,7),true,(104559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 6, 69, 74, 75, 15],⟨areaIndex (2,4,7),true,(124489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[51, 62, 65, 66, 27, 24, 10],⟨areaIndex (1,2,8),true,(305053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[6, 62, 8, 67, 95, 94, 2],⟨areaIndex (0,1,8),true,(55951/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[7, 63, 9, 68, 78, 2],⟨areaIndex (2,4,8),true,(125981/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 88, 63],⟨areaIndex (0,8,9),true,(83871/250000)⟩⟩, .regular ⟨.polynomial 13,[12, 83, 79],⟨areaIndex (1,2,3),true,(30357/100000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 80, 5],⟨areaIndex (3,4,7),false,(594247/1000000)⟩⟩, .regular ⟨.polynomial 1,[15, 3, 72],⟨areaIndex (2,3,8),false,(118551/200000)⟩⟩,
   .regular ⟨.polynomial 24,[82, 77, 14],⟨areaIndex (2,3,8),true,(142379/500000)⟩⟩, .regular ⟨.polynomial 25,[74, 15, 69],⟨areaIndex (3,4,7),true,(142379/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(142379/500000)⟩, ⟨areaIndex (2,3,8),true,(142379/500000)⟩, ⟨areaIndex (2,3,8),false,(118551/200000)⟩,
   ⟨areaIndex (3,4,7),false,(594247/1000000)⟩, ⟨areaIndex (1,2,3),true,(30357/100000)⟩, ⟨areaIndex (0,8,9),true,(83871/250000)⟩,
   ⟨areaIndex (2,4,8),true,(125981/1000000)⟩, ⟨areaIndex (0,1,8),true,(55951/500000)⟩, ⟨areaIndex (1,2,8),true,(305053/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(124489/1000000)⟩, ⟨areaIndex (0,1,7),true,(104559/1000000)⟩, ⟨areaIndex (2,3,8),false,(9439/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[4, 27, 19, 85, 49],⟨areaIndex (1,2,4),true,(368969/1000000)⟩⟩, .regular ⟨.polynomial 2,[86, 80, 85, 7, 3],⟨areaIndex (2,4,7),true,(2573/20000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 79, 91, 87, 67],⟨areaIndex (2,3,5),true,(212721/500000)⟩⟩, .regular ⟨.polynomial 16,[68, 52, 7, 80, 88],⟨areaIndex (1,3,5),false,(161419/200000)⟩⟩,
   .regular ⟨.polynomial 26,[92, 79, 25, 4, 69],⟨areaIndex (3,7,8),true,(100597/1000000)⟩⟩, .regular ⟨.polynomial 5,[28, 82, 100, 90, 53],⟨areaIndex (0,3,4),true,(442139/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 83, 61, 91, 71],⟨areaIndex (2,4,5),true,(25203/125000)⟩⟩, .regular ⟨.polynomial 18,[72, 55, 62, 92, 6],⟨areaIndex (3,4,5),false,(106399/200000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 56, 7, 85, 93],⟨areaIndex (1,4,5),false,(246003/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 80, 64, 15, 57],⟨areaIndex (1,4,8),true,(158041/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[95, 80, 8, 85, 13],⟨areaIndex (2,4,8),true,(25749/200000)⟩⟩, .regular ⟨.polynomial 19,[112, 4, 106, 30, 2],⟨areaIndex (0,2,5),true,(47501/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(47501/250000)⟩, ⟨areaIndex (2,4,8),true,(25749/200000)⟩, ⟨areaIndex (1,4,8),true,(158041/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(246003/1000000)⟩, ⟨areaIndex (3,4,5),false,(106399/200000)⟩, ⟨areaIndex (2,4,5),true,(25203/125000)⟩,
   ⟨areaIndex (0,3,4),true,(442139/1000000)⟩, ⟨areaIndex (3,7,8),true,(100597/1000000)⟩, ⟨areaIndex (1,3,5),false,(161419/200000)⟩,
   ⟨areaIndex (2,3,5),true,(212721/500000)⟩, ⟨areaIndex (2,4,7),true,(2573/20000)⟩, ⟨areaIndex (1,2,4),true,(368969/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[31, 89, 67, 9, 60],⟨areaIndex (1,3,5),true,(85887/200000)⟩⟩, .regular ⟨.polynomial 29,[21, 107, 91, 23, 104, 28, 25],⟨areaIndex (0,2,7),true,(9471/100000)⟩⟩,
   .regular ⟨.polynomial 20,[113, 69, 99, 115, 8, 33, 10],⟨areaIndex (0,2,4),true,(283389/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 89, 110, 16, 3, 90, 63],⟨areaIndex (0,3,8),true,(115209/500000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 90, 71, 17, 35, 91, 64],⟨areaIndex (1,3,8),true,(307367/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 113, 101],⟨areaIndex (0,2,3),true,(28071/100000)⟩⟩,
   .regular ⟨.polynomial 31,[102, 97, 13],⟨areaIndex (2,3,8),true,(286597/1000000)⟩⟩, .regular ⟨.polynomial 32,[94, 14, 89],⟨areaIndex (3,4,7),true,(286597/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[24],⟨areaIndex (1,2,5),true,(30357/100000)⟩⟩, .regular ⟨.polynomial 11,[14],⟨areaIndex (2,3,4),false,(99797/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[35, 91, 116, 37, 126, 30, 113],⟨areaIndex (1,2,7),true,(119101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[88, 98, 13, 6, 111, 3],⟨areaIndex (3,7,8),true,(13521/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(13521/125000)⟩, ⟨areaIndex (1,2,7),true,(119101/1000000)⟩, ⟨areaIndex (2,3,4),false,(99797/125000)⟩,
   ⟨areaIndex (1,2,5),true,(30357/100000)⟩, ⟨areaIndex (3,4,7),true,(286597/1000000)⟩, ⟨areaIndex (2,3,8),true,(286597/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(28071/100000)⟩, ⟨areaIndex (1,3,8),true,(307367/1000000)⟩, ⟨areaIndex (0,3,8),true,(115209/500000)⟩,
   ⟨areaIndex (0,2,4),true,(283389/1000000)⟩, ⟨areaIndex (0,2,7),true,(9471/100000)⟩, ⟨areaIndex (1,3,5),true,(85887/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[88, 96, 110, 112, 31, 8, 29],⟨areaIndex (0,7,8),true,(157093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 5, 23, 109, 3],⟨areaIndex (3,4,7),false,(288363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[4, 101, 15, 7, 123, 93, 92],⟨areaIndex (0,8,9),false,(751829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 102, 16, 8, 6, 14, 82],⟨areaIndex (1,5,8),true,(185141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[6, 103, 17, 9, 119, 92, 90],⟨areaIndex (1,8,9),false,(374319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 104, 18, 10, 7],⟨areaIndex (2,3,8),false,(576631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 6, 109, 114, 134, 133, 37],⟨areaIndex (0,1,7),true,(105419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 7, 110, 115, 10, 18, 3],⟨areaIndex (1,5,7),true,(61689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[2, 8, 111, 116, 117, 21],⟨areaIndex (2,4,7),true,(132693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[25, 104, 107, 108, 37, 32, 12],⟨areaIndex (1,2,8),true,(157501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[8, 104, 10, 109, 137, 136, 3],⟨areaIndex (0,1,8),true,(11283/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[9, 105, 11, 110, 120, 2],⟨areaIndex (2,4,8),true,(33327/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(33327/250000)⟩, ⟨areaIndex (0,1,8),true,(11283/100000)⟩, ⟨areaIndex (1,2,8),true,(157501/500000)⟩,
   ⟨areaIndex (2,4,7),true,(132693/1000000)⟩, ⟨areaIndex (1,5,7),true,(61689/250000)⟩, ⟨areaIndex (0,1,7),true,(105419/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(576631/1000000)⟩, ⟨areaIndex (1,8,9),false,(374319/500000)⟩, ⟨areaIndex (1,5,8),true,(185141/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(751829/1000000)⟩, ⟨areaIndex (3,4,7),false,(288363/500000)⟩, ⟨areaIndex (0,7,8),true,(157093/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[11, 130, 105],⟨areaIndex (0,8,9),true,(343093/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 125, 121],⟨areaIndex (1,2,3),true,(305101/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 122, 5],⟨areaIndex (3,4,7),false,(572683/1000000)⟩⟩, .regular ⟨.polynomial 1,[17, 3, 114],⟨areaIndex (2,3,8),false,(143017/250000)⟩⟩,
   .regular ⟨.polynomial 24,[124, 119, 16],⟨areaIndex (2,3,8),true,(36771/125000)⟩⟩, .regular ⟨.polynomial 25,[116, 17, 111],⟨areaIndex (3,4,7),true,(36771/125000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 35, 21, 127, 91],⟨areaIndex (1,2,4),true,(377521/1000000)⟩⟩, .regular ⟨.polynomial 2,[128, 122, 127, 7, 3],⟨areaIndex (2,4,7),true,(134493/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[147, 2, 38, 132, 109],⟨areaIndex (0,3,7),true,(23919/250000)⟩⟩, .regular ⟨.polynomial 16,[7, 122, 32, 130, 110],⟨areaIndex (2,3,5),true,(428417/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[111, 95, 8, 123, 131],⟨areaIndex (1,3,5),false,(10081/12500)⟩⟩, .regular ⟨.polynomial 26,[135, 122, 30, 5, 112],⟨areaIndex (3,7,8),true,(11077/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(11077/100000)⟩, ⟨areaIndex (1,3,5),false,(10081/12500)⟩, ⟨areaIndex (2,3,5),true,(428417/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(23919/250000)⟩, ⟨areaIndex (2,4,7),true,(134493/1000000)⟩, ⟨areaIndex (1,2,4),true,(377521/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(36771/125000)⟩, ⟨areaIndex (2,3,8),true,(36771/125000)⟩, ⟨areaIndex (2,3,8),false,(143017/250000)⟩,
   ⟨areaIndex (3,4,7),false,(572683/1000000)⟩, ⟨areaIndex (1,2,3),true,(305101/1000000)⟩, ⟨areaIndex (0,8,9),true,(343093/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 5,[33, 125, 143, 133, 96],⟨areaIndex (0,3,4),true,(93861/200000)⟩⟩, .regular ⟨.polynomial 18,[6, 126, 104, 134, 114],⟨areaIndex (2,4,5),true,(51073/250000)⟩⟩,
   .regular ⟨.polynomial 18,[115, 98, 105, 135, 7],⟨areaIndex (3,4,5),false,(64993/125000)⟩⟩, .regular ⟨.polynomial 18,[116, 99, 8, 128, 136],⟨areaIndex (1,4,5),false,(48513/200000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 123, 107, 16, 100],⟨areaIndex (1,4,8),true,(16331/100000)⟩⟩, .regular ⟨.polynomial 6,[138, 123, 9, 128, 14],⟨areaIndex (2,4,8),true,(134541/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[155, 4, 149, 33, 2],⟨areaIndex (0,2,5),true,(38943/200000)⟩⟩, .regular ⟨.polynomial 28,[34, 132, 110, 9, 103],⟨areaIndex (1,3,5),true,(216443/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 150, 134, 25, 147, 31, 27],⟨areaIndex (0,2,7),true,(97933/1000000)⟩⟩, .regular ⟨.polynomial 20,[39, 112, 142, 158, 8, 36, 10],⟨areaIndex (0,2,4),true,(29549/100000)⟩⟩,
   .regular ⟨.polynomial 34,[143, 26, 135, 35, 8, 146, 107],⟨areaIndex (1,4,7),true,(154977/500000)⟩⟩, .regular ⟨.polynomial 21,[1, 133, 154, 18, 4, 134, 107],⟨areaIndex (0,3,8),true,(238387/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(238387/1000000)⟩, ⟨areaIndex (1,4,7),true,(154977/500000)⟩, ⟨areaIndex (0,2,4),true,(29549/100000)⟩,
   ⟨areaIndex (0,2,7),true,(97933/1000000)⟩, ⟨areaIndex (1,3,5),true,(216443/500000)⟩, ⟨areaIndex (0,2,5),true,(38943/200000)⟩,
   ⟨areaIndex (2,4,8),true,(134541/1000000)⟩, ⟨areaIndex (1,4,8),true,(16331/100000)⟩, ⟨areaIndex (1,4,5),false,(48513/200000)⟩,
   ⟨areaIndex (3,4,5),false,(64993/125000)⟩, ⟨areaIndex (2,4,5),true,(51073/250000)⟩, ⟨areaIndex (0,3,4),true,(93861/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[17, 134, 115, 19, 39, 135, 108],⟨areaIndex (1,3,8),true,(39273/125000)⟩⟩, .regular ⟨.polynomial 30,[4, 16, 145],⟨areaIndex (0,2,3),true,(286609/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[146, 141, 14],⟨areaIndex (2,3,8),true,(29677/100000)⟩⟩, .regular ⟨.polynomial 32,[138, 15, 133],⟨areaIndex (3,4,7),true,(29677/100000)⟩⟩,
   .regular ⟨.polynomial 9,[26],⟨areaIndex (1,2,5),true,(305101/1000000)⟩⟩, .regular ⟨.polynomial 11,[15],⟨areaIndex (2,3,4),false,(198927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[39, 135, 160, 41, 170, 32, 157],⟨areaIndex (1,2,7),true,(120461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[132, 142, 14, 6, 155, 3],⟨areaIndex (3,7,8),true,(56963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[132, 140, 154, 156, 33, 8, 31],⟨areaIndex (0,7,8),true,(159833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 5, 25, 153, 3],⟨areaIndex (3,4,7),false,(113643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[4, 145, 16, 7, 167, 137, 136],⟨areaIndex (0,8,9),false,(750721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 146, 17, 8, 6, 15, 126],⟨areaIndex (1,5,8),true,(94233/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(94233/500000)⟩, ⟨areaIndex (0,8,9),false,(750721/1000000)⟩, ⟨areaIndex (3,4,7),false,(113643/200000)⟩,
   ⟨areaIndex (0,7,8),true,(159833/1000000)⟩, ⟨areaIndex (3,7,8),true,(56963/500000)⟩, ⟨areaIndex (1,2,7),true,(120461/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(198927/250000)⟩, ⟨areaIndex (1,2,5),true,(305101/1000000)⟩, ⟨areaIndex (3,4,7),true,(29677/100000)⟩,
   ⟨areaIndex (2,3,8),true,(29677/100000)⟩, ⟨areaIndex (0,2,3),true,(286609/1000000)⟩, ⟨areaIndex (1,3,8),true,(39273/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[6, 147, 18, 9, 163, 136, 134],⟨areaIndex (1,8,9),false,(746763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 148, 19, 10, 7],⟨areaIndex (2,3,8),false,(568167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 6, 153, 158, 178, 177, 39],⟨areaIndex (0,1,7),true,(21151/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 7, 154, 159, 10, 19, 3],⟨areaIndex (1,5,7),true,(12593/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[2, 8, 155, 160, 161, 22],⟨areaIndex (2,4,7),true,(135619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[26, 148, 151, 152, 39, 34, 12],⟨areaIndex (1,2,8),true,(159027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[8, 148, 10, 153, 181, 180, 3],⟨areaIndex (0,1,8),true,(14139/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[9, 149, 11, 154, 164, 2],⟨areaIndex (2,4,8),true,(16973/125000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 174, 149],⟨areaIndex (0,8,9),true,(345833/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 169, 165],⟨areaIndex (1,2,3),true,(306461/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 166, 5],⟨areaIndex (3,4,7),false,(567089/1000000)⟩⟩, .regular ⟨.polynomial 1,[17, 3, 158],⟨areaIndex (2,3,8),false,(141731/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(141731/250000)⟩, ⟨areaIndex (3,4,7),false,(567089/1000000)⟩, ⟨areaIndex (1,2,3),true,(306461/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(345833/1000000)⟩, ⟨areaIndex (2,4,8),true,(16973/125000)⟩, ⟨areaIndex (0,1,8),true,(14139/125000)⟩,
   ⟨areaIndex (1,2,8),true,(159027/500000)⟩, ⟨areaIndex (2,4,7),true,(135619/1000000)⟩, ⟨areaIndex (1,5,7),true,(12593/50000)⟩,
   ⟨areaIndex (0,1,7),true,(21151/200000)⟩, ⟨areaIndex (2,3,8),false,(568167/1000000)⟩, ⟨areaIndex (1,8,9),false,(746763/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[168, 163, 16],⟨areaIndex (2,3,8),true,(149963/500000)⟩⟩, .regular ⟨.polynomial 25,[160, 17, 155],⟨areaIndex (3,4,7),true,(149963/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 36, 21, 171, 135],⟨areaIndex (1,2,4),true,(380509/1000000)⟩⟩, .regular ⟨.polynomial 2,[172, 166, 171, 7, 3],⟨areaIndex (2,4,7),true,(3403/25000)⟩⟩,
   .regular ⟨.polynomial 33,[191, 2, 39, 176, 153],⟨areaIndex (0,3,7),true,(49737/500000)⟩⟩, .regular ⟨.polynomial 16,[7, 166, 33, 174, 154],⟨areaIndex (2,3,5),true,(431519/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[155, 139, 8, 167, 175],⟨areaIndex (1,3,5),false,(805933/1000000)⟩⟩, .regular ⟨.polynomial 26,[179, 166, 30, 5, 156],⟨areaIndex (3,7,8),true,(23007/200000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 169, 187, 177, 140],⟨areaIndex (0,3,4),true,(240169/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 170, 148, 178, 158],⟨areaIndex (2,4,5),true,(25653/125000)⟩⟩,
   .regular ⟨.polynomial 18,[159, 142, 149, 179, 7],⟨areaIndex (3,4,5),false,(515861/1000000)⟩⟩, .regular ⟨.polynomial 18,[160, 143, 8, 172, 180],⟨areaIndex (1,4,5),false,(60341/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(60341/250000)⟩, ⟨areaIndex (3,4,5),false,(515861/1000000)⟩, ⟨areaIndex (2,4,5),true,(25653/125000)⟩,
   ⟨areaIndex (0,3,4),true,(240169/500000)⟩, ⟨areaIndex (3,7,8),true,(23007/200000)⟩, ⟨areaIndex (1,3,5),false,(805933/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(431519/1000000)⟩, ⟨areaIndex (0,3,7),true,(49737/500000)⟩, ⟨areaIndex (2,4,7),true,(3403/25000)⟩,
   ⟨areaIndex (1,2,4),true,(380509/1000000)⟩, ⟨areaIndex (3,4,7),true,(149963/500000)⟩, ⟨areaIndex (2,3,8),true,(149963/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[186, 166, 37, 171, 13],⟨areaIndex (1,4,8),true,(165753/1000000)⟩⟩, .regular ⟨.polynomial 6,[182, 167, 9, 172, 14],⟨areaIndex (2,4,8),true,(27227/200000)⟩⟩,
   .regular ⟨.polynomial 19,[199, 4, 193, 33, 2],⟨areaIndex (0,2,5),true,(196633/1000000)⟩⟩, .regular ⟨.polynomial 28,[34, 176, 154, 9, 147],⟨areaIndex (1,3,5),true,(108853/250000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 194, 178, 25, 191, 31, 27],⟨areaIndex (0,2,7),true,(49513/500000)⟩⟩, .regular ⟨.polynomial 20,[39, 156, 186, 202, 8, 36, 10],⟨areaIndex (0,2,4),true,(12063/40000)⟩⟩,
   .regular ⟨.polynomial 34,[187, 26, 179, 35, 8, 190, 151],⟨areaIndex (1,4,7),true,(315513/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 177, 198, 18, 4, 178, 151],⟨areaIndex (0,3,8),true,(24257/100000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 178, 159, 19, 39, 179, 152],⟨areaIndex (1,3,8),true,(63531/200000)⟩⟩, .regular ⟨.polynomial 30,[4, 16, 189],⟨areaIndex (0,2,3),true,(583/2000)⟩⟩,
   .regular ⟨.polynomial 31,[190, 185, 14],⟨areaIndex (2,3,8),true,(60207/200000)⟩⟩, .regular ⟨.polynomial 32,[182, 15, 177],⟨areaIndex (3,4,7),true,(60207/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(60207/200000)⟩, ⟨areaIndex (2,3,8),true,(60207/200000)⟩, ⟨areaIndex (0,2,3),true,(583/2000)⟩,
   ⟨areaIndex (1,3,8),true,(63531/200000)⟩, ⟨areaIndex (0,3,8),true,(24257/100000)⟩, ⟨areaIndex (1,4,7),true,(315513/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(12063/40000)⟩, ⟨areaIndex (0,2,7),true,(49513/500000)⟩, ⟨areaIndex (1,3,5),true,(108853/250000)⟩,
   ⟨areaIndex (0,2,5),true,(196633/1000000)⟩, ⟨areaIndex (2,4,8),true,(27227/200000)⟩, ⟨areaIndex (1,4,8),true,(165753/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 9,[26],⟨areaIndex (1,2,5),true,(306461/1000000)⟩⟩, .regular ⟨.polynomial 11,[15],⟨areaIndex (2,3,4),false,(99347/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[39, 179, 204, 41, 214, 32, 201],⟨areaIndex (1,2,7),true,(120879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[176, 186, 14, 6, 199, 3],⟨areaIndex (3,7,8),true,(116593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[176, 184, 198, 200, 33, 8, 31],⟨areaIndex (0,7,8),true,(32191/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 5, 25, 197, 3],⟨areaIndex (3,4,7),false,(70707/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[4, 189, 16, 7, 211, 181, 180],⟨areaIndex (0,8,9),false,(375191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 190, 17, 8, 6, 15, 170],⟨areaIndex (1,5,8),true,(189793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 191, 18, 9, 6],⟨areaIndex (2,3,8),false,(565641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 5, 196, 201, 221, 220, 38],⟨areaIndex (0,1,7),true,(105859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 6, 197, 202, 9, 18, 2],⟨areaIndex (1,5,7),true,(15889/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[2, 7, 198, 203, 204, 21],⟨areaIndex (2,4,7),true,(68243/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(68243/500000)⟩, ⟨areaIndex (1,5,7),true,(15889/62500)⟩, ⟨areaIndex (0,1,7),true,(105859/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(565641/1000000)⟩, ⟨areaIndex (1,5,8),true,(189793/1000000)⟩, ⟨areaIndex (0,8,9),false,(375191/500000)⟩,
   ⟨areaIndex (3,4,7),false,(70707/125000)⟩, ⟨areaIndex (0,7,8),true,(32191/200000)⟩, ⟨areaIndex (3,7,8),true,(116593/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(120879/1000000)⟩, ⟨areaIndex (2,3,4),false,(99347/125000)⟩, ⟨areaIndex (1,2,5),true,(306461/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[25, 191, 194, 195, 38, 33, 11],⟨areaIndex (1,2,8),true,(31981/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[7, 191, 9, 196, 224, 223, 3],⟨areaIndex (0,1,8),true,(56581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[8, 192, 10, 197, 207, 2],⟨areaIndex (2,4,8),true,(6827/50000)⟩⟩, .regular ⟨.polynomial 12,[10, 217, 192],⟨areaIndex (0,8,9),true,(69391/200000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 212, 208],⟨areaIndex (1,2,3),true,(306879/1000000)⟩⟩, .regular ⟨.polynomial 0,[15, 209, 5],⟨areaIndex (3,4,7),false,(56529/100000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 3, 201],⟨areaIndex (2,3,8),false,(141309/250000)⟩⟩, .regular ⟨.polynomial 24,[211, 206, 15],⟨areaIndex (2,3,8),true,(302593/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[203, 16, 198],⟨areaIndex (3,4,7),true,(302593/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 35, 20, 214, 178],⟨areaIndex (1,2,4),true,(191167/500000)⟩⟩,
   .regular ⟨.polynomial 2,[215, 209, 214, 7, 3],⟨areaIndex (2,4,7),true,(136651/1000000)⟩⟩, .regular ⟨.polynomial 33,[234, 2, 38, 219, 196],⟨areaIndex (0,3,7),true,(6317/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(6317/62500)⟩, ⟨areaIndex (2,4,7),true,(136651/1000000)⟩, ⟨areaIndex (1,2,4),true,(191167/500000)⟩,
   ⟨areaIndex (3,4,7),true,(302593/1000000)⟩, ⟨areaIndex (2,3,8),true,(302593/1000000)⟩, ⟨areaIndex (2,3,8),false,(141309/250000)⟩,
   ⟨areaIndex (3,4,7),false,(56529/100000)⟩, ⟨areaIndex (1,2,3),true,(306879/1000000)⟩, ⟨areaIndex (0,8,9),true,(69391/200000)⟩,
   ⟨areaIndex (2,4,8),true,(6827/50000)⟩, ⟨areaIndex (0,1,8),true,(56581/500000)⟩, ⟨areaIndex (1,2,8),true,(31981/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[7, 209, 32, 217, 197],⟨areaIndex (2,3,5),true,(433609/1000000)⟩⟩, .regular ⟨.polynomial 16,[198, 182, 8, 210, 218],⟨areaIndex (1,3,5),false,(161153/200000)⟩⟩,
   .regular ⟨.polynomial 26,[222, 209, 29, 5, 199],⟨areaIndex (3,7,8),true,(58573/500000)⟩⟩, .regular ⟨.polynomial 5,[33, 212, 230, 220, 183],⟨areaIndex (0,3,4),true,(485887/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 213, 191, 221, 201],⟨areaIndex (2,4,5),true,(102897/500000)⟩⟩, .regular ⟨.polynomial 18,[202, 185, 192, 222, 7],⟨areaIndex (3,4,5),false,(256699/500000)⟩⟩,
   .regular ⟨.polynomial 18,[203, 186, 8, 215, 223],⟨areaIndex (1,4,5),false,(24063/100000)⟩⟩, .regular ⟨.polynomial 35,[229, 209, 36, 214, 13],⟨areaIndex (1,4,8),true,(33439/200000)⟩⟩,
   .regular ⟨.polynomial 6,[225, 210, 9, 215, 14],⟨areaIndex (2,4,8),true,(8541/62500)⟩⟩, .regular ⟨.polynomial 19,[242, 4, 236, 32, 2],⟨areaIndex (0,2,5),true,(197979/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[33, 219, 197, 9, 190],⟨areaIndex (1,3,5),true,(218707/500000)⟩⟩, .regular ⟨.polynomial 20,[37, 198, 228, 244, 7, 34, 9],⟨areaIndex (0,2,4),true,(76309/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(76309/250000)⟩, ⟨areaIndex (1,3,5),true,(218707/500000)⟩, ⟨areaIndex (0,2,5),true,(197979/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(8541/62500)⟩, ⟨areaIndex (1,4,8),true,(33439/200000)⟩, ⟨areaIndex (1,4,5),false,(24063/100000)⟩,
   ⟨areaIndex (3,4,5),false,(256699/500000)⟩, ⟨areaIndex (2,4,5),true,(102897/500000)⟩, ⟨areaIndex (0,3,4),true,(485887/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(58573/500000)⟩, ⟨areaIndex (1,3,5),false,(161153/200000)⟩, ⟨areaIndex (2,3,5),true,(433609/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[229, 25, 221, 33, 7, 232, 193],⟨areaIndex (1,4,7),true,(39753/125000)⟩⟩, .regular ⟨.polynomial 36,[248, 14, 9, 34, 247, 229, 210],⟨areaIndex (0,2,7),true,(49873/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 220, 241, 18, 4, 221, 194],⟨areaIndex (0,3,8),true,(122451/500000)⟩⟩, .regular ⟨.polynomial 22,[17, 221, 202, 19, 38, 222, 195],⟨areaIndex (1,3,8),true,(63919/200000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 16, 232],⟨areaIndex (0,2,3),true,(146909/500000)⟩⟩, .regular ⟨.polynomial 31,[233, 228, 14],⟨areaIndex (2,3,8),true,(151573/500000)⟩⟩,
   .regular ⟨.polynomial 32,[225, 15, 220],⟨areaIndex (3,4,7),true,(151573/500000)⟩⟩, .regular ⟨.polynomial 9,[26],⟨areaIndex (1,2,5),true,(306879/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15],⟨areaIndex (2,3,4),false,(397103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 222, 247, 40, 257, 32, 244],⟨areaIndex (1,2,7),true,(12111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[219, 229, 14, 6, 242, 3],⟨areaIndex (3,7,8),true,(59/500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[219, 227, 241, 243, 33, 8, 31],⟨areaIndex (0,7,8),true,(20181/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(20181/125000)⟩, ⟨areaIndex (3,7,8),true,(59/500)⟩, ⟨areaIndex (1,2,7),true,(12111/100000)⟩,
   ⟨areaIndex (2,3,4),false,(397103/500000)⟩, ⟨areaIndex (1,2,5),true,(306879/1000000)⟩, ⟨areaIndex (3,4,7),true,(151573/500000)⟩,
   ⟨areaIndex (2,3,8),true,(151573/500000)⟩, ⟨areaIndex (0,2,3),true,(146909/500000)⟩, ⟨areaIndex (1,3,8),true,(63919/200000)⟩,
   ⟨areaIndex (0,3,8),true,(122451/500000)⟩, ⟨areaIndex (0,2,7),true,(49873/500000)⟩, ⟨areaIndex (1,4,7),true,(39753/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 5, 25, 240, 3],⟨areaIndex (3,4,7),false,(112911/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[4, 232, 16, 7, 254, 224, 223],⟨areaIndex (0,8,9),false,(187557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 233, 17, 8, 6, 15, 213],⟨areaIndex (1,5,8),true,(38091/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 234, 18, 9, 6],⟨areaIndex (2,3,8),false,(11291/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 5, 239, 244, 264, 263, 38],⟨areaIndex (0,1,7),true,(26473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 6, 240, 245, 9, 18, 2],⟨areaIndex (1,5,7),true,(255471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[2, 7, 241, 246, 247, 21],⟨areaIndex (2,4,7),true,(34209/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[25, 234, 237, 238, 38, 33, 11],⟨areaIndex (1,2,8),true,(320547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[7, 234, 9, 239, 267, 266, 3],⟨areaIndex (0,1,8),true,(56591/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[8, 235, 10, 240, 250, 2],⟨areaIndex (2,4,8),true,(4277/31250)⟩⟩,
   .regular ⟨.polynomial 12,[10, 260, 235],⟨areaIndex (0,8,9),true,(43431/125000)⟩⟩, .regular ⟨.polynomial 13,[13, 255, 251],⟨areaIndex (1,2,3),true,(30711/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(30711/100000)⟩, ⟨areaIndex (0,8,9),true,(43431/125000)⟩, ⟨areaIndex (2,4,8),true,(4277/31250)⟩,
   ⟨areaIndex (0,1,8),true,(56591/500000)⟩, ⟨areaIndex (1,2,8),true,(320547/1000000)⟩, ⟨areaIndex (2,4,7),true,(34209/250000)⟩,
   ⟨areaIndex (1,5,7),true,(255471/1000000)⟩, ⟨areaIndex (0,1,7),true,(26473/250000)⟩, ⟨areaIndex (2,3,8),false,(11291/20000)⟩,
   ⟨areaIndex (1,5,8),true,(38091/200000)⟩, ⟨areaIndex (0,8,9),false,(187557/250000)⟩, ⟨areaIndex (3,4,7),false,(112911/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 0,[15, 252, 5],⟨areaIndex (3,4,7),false,(56437/100000)⟩⟩, .regular ⟨.polynomial 1,[16, 3, 244],⟨areaIndex (2,3,8),false,(282171/500000)⟩⟩,
   .regular ⟨.polynomial 24,[254, 249, 15],⟨areaIndex (2,3,8),true,(38/125)⟩⟩, .regular ⟨.polynomial 25,[246, 16, 241],⟨areaIndex (3,4,7),true,(38/125)⟩⟩,
   .regular ⟨.polynomial 14,[4, 35, 20, 257, 221],⟨areaIndex (1,2,4),true,(95761/250000)⟩⟩, .regular ⟨.polynomial 2,[258, 252, 257, 7, 3],⟨areaIndex (2,4,7),true,(136921/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[277, 2, 38, 262, 239],⟨areaIndex (0,3,7),true,(101887/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 252, 32, 260, 240],⟨areaIndex (2,3,5),true,(87047/200000)⟩⟩,
   .regular ⟨.polynomial 16,[241, 225, 8, 253, 261],⟨areaIndex (1,3,5),false,(100709/125000)⟩⟩, .regular ⟨.polynomial 26,[265, 252, 29, 5, 242],⟨areaIndex (3,7,8),true,(23661/200000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 255, 273, 263, 226],⟨areaIndex (0,3,4),true,(61153/125000)⟩⟩, .regular ⟨.polynomial 18,[6, 256, 234, 264, 244],⟨areaIndex (2,4,5),true,(41203/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(41203/200000)⟩, ⟨areaIndex (0,3,4),true,(61153/125000)⟩, ⟨areaIndex (3,7,8),true,(23661/200000)⟩,
   ⟨areaIndex (1,3,5),false,(100709/125000)⟩, ⟨areaIndex (2,3,5),true,(87047/200000)⟩, ⟨areaIndex (0,3,7),true,(101887/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(136921/1000000)⟩, ⟨areaIndex (1,2,4),true,(95761/250000)⟩, ⟨areaIndex (3,4,7),true,(38/125)⟩,
   ⟨areaIndex (2,3,8),true,(38/125)⟩, ⟨areaIndex (2,3,8),false,(282171/500000)⟩, ⟨areaIndex (3,4,7),false,(56437/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 18,[245, 228, 235, 265, 7],⟨areaIndex (3,4,5),false,(512447/1000000)⟩⟩, .regular ⟨.polynomial 18,[246, 229, 8, 258, 266],⟨areaIndex (1,4,5),false,(48069/200000)⟩⟩,
   .regular ⟨.polynomial 35,[272, 252, 37, 257, 13],⟨areaIndex (1,4,8),true,(167881/1000000)⟩⟩, .regular ⟨.polynomial 6,[268, 253, 9, 258, 14],⟨areaIndex (2,4,8),true,(136923/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[285, 4, 279, 32, 2],⟨areaIndex (0,2,5),true,(198461/1000000)⟩⟩, .regular ⟨.polynomial 28,[33, 262, 240, 9, 233],⟨areaIndex (1,3,5),true,(438387/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 241, 271, 287, 7, 34, 9],⟨areaIndex (0,2,4),true,(61423/200000)⟩⟩, .regular ⟨.polynomial 34,[272, 25, 264, 33, 7, 275, 236],⟨areaIndex (1,4,7),true,(159671/500000)⟩⟩,
   .regular ⟨.polynomial 36,[291, 14, 9, 34, 290, 272, 253],⟨areaIndex (0,2,7),true,(100369/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 263, 284, 18, 4, 264, 237],⟨areaIndex (0,3,8),true,(246047/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 264, 245, 19, 38, 265, 238],⟨areaIndex (1,3,8),true,(6409/20000)⟩⟩, .regular ⟨.polynomial 30,[2, 16, 275],⟨areaIndex (0,2,3),true,(36907/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(36907/125000)⟩, ⟨areaIndex (1,3,8),true,(6409/20000)⟩, ⟨areaIndex (0,3,8),true,(246047/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(100369/1000000)⟩, ⟨areaIndex (1,4,7),true,(159671/500000)⟩, ⟨areaIndex (0,2,4),true,(61423/200000)⟩,
   ⟨areaIndex (1,3,5),true,(438387/1000000)⟩, ⟨areaIndex (0,2,5),true,(198461/1000000)⟩, ⟨areaIndex (2,4,8),true,(136923/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(167881/1000000)⟩, ⟨areaIndex (1,4,5),false,(48069/200000)⟩, ⟨areaIndex (3,4,5),false,(512447/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[276, 271, 14],⟨areaIndex (2,3,8),true,(60861/200000)⟩⟩, .regular ⟨.polynomial 32,[268, 15, 263],⟨areaIndex (3,4,7),true,(60861/200000)⟩⟩,
   .regular ⟨.polynomial 9,[26],⟨areaIndex (1,2,5),true,(30711/100000)⟩⟩, .regular ⟨.polynomial 11,[15],⟨areaIndex (2,3,4),false,(158797/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 265, 290, 40, 300, 32, 287],⟨areaIndex (1,2,7),true,(121207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[262, 272, 14, 6, 285, 3],⟨areaIndex (3,7,8),true,(23741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[262, 270, 284, 286, 33, 8, 31],⟨areaIndex (0,7,8),true,(161679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 5, 25, 283, 3],⟨areaIndex (3,4,7),false,(17627/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[4, 275, 16, 7, 297, 267, 266],⟨areaIndex (0,8,9),false,(750161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 276, 17, 8, 6, 15, 256],⟨areaIndex (1,5,8),true,(190781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 277, 18, 9, 6],⟨areaIndex (2,3,8),false,(282031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 5, 282, 287, 307, 306, 38],⟨areaIndex (0,1,7),true,(52953/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(52953/500000)⟩, ⟨areaIndex (2,3,8),false,(282031/500000)⟩, ⟨areaIndex (1,5,8),true,(190781/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(750161/1000000)⟩, ⟨areaIndex (3,4,7),false,(17627/31250)⟩, ⟨areaIndex (0,7,8),true,(161679/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(23741/200000)⟩, ⟨areaIndex (1,2,7),true,(121207/1000000)⟩, ⟨areaIndex (2,3,4),false,(158797/200000)⟩,
   ⟨areaIndex (1,2,5),true,(30711/100000)⟩, ⟨areaIndex (3,4,7),true,(60861/200000)⟩, ⟨areaIndex (2,3,8),true,(60861/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 6, 283, 288, 9, 18, 2],⟨areaIndex (1,5,7),true,(128043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[2, 7, 284, 289, 290, 21],⟨areaIndex (2,4,7),true,(68499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[25, 277, 280, 281, 38, 33, 11],⟨areaIndex (1,2,8),true,(32089/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[7, 277, 9, 282, 310, 309, 3],⟨areaIndex (0,1,8),true,(113191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[8, 278, 10, 283, 293, 2],⟨areaIndex (2,4,8),true,(13701/100000)⟩⟩, .regular ⟨.polynomial 12,[10, 303, 278],⟨areaIndex (0,8,9),true,(347679/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 298, 294],⟨areaIndex (1,2,3),true,(307207/1000000)⟩⟩, .regular ⟨.polynomial 0,[15, 295, 5],⟨areaIndex (3,4,7),false,(563987/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 3, 287],⟨areaIndex (2,3,8),false,(22559/40000)⟩⟩, .regular ⟨.polynomial 24,[297, 292, 15],⟨areaIndex (2,3,8),true,(60941/200000)⟩⟩,
   .regular ⟨.polynomial 25,[289, 16, 284],⟨areaIndex (3,4,7),true,(60941/200000)⟩⟩, .regular ⟨.polynomial 14,[4, 35, 20, 300, 264],⟨areaIndex (1,2,4),true,(383389/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(383389/1000000)⟩, ⟨areaIndex (3,4,7),true,(60941/200000)⟩, ⟨areaIndex (2,3,8),true,(60941/200000)⟩,
   ⟨areaIndex (2,3,8),false,(22559/40000)⟩, ⟨areaIndex (3,4,7),false,(563987/1000000)⟩, ⟨areaIndex (1,2,3),true,(307207/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(347679/1000000)⟩, ⟨areaIndex (2,4,8),true,(13701/100000)⟩, ⟨areaIndex (0,1,8),true,(113191/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(32089/100000)⟩, ⟨areaIndex (2,4,7),true,(68499/500000)⟩, ⟨areaIndex (1,5,7),true,(128043/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 2,[301, 295, 300, 7, 3],⟨areaIndex (2,4,7),true,(68517/500000)⟩⟩, .regular ⟨.polynomial 33,[320, 2, 38, 305, 282],⟨areaIndex (0,3,7),true,(102353/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 295, 32, 303, 283],⟨areaIndex (2,3,5),true,(21801/50000)⟩⟩, .regular ⟨.polynomial 16,[284, 268, 8, 296, 304],⟨areaIndex (1,3,5),false,(805633/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[308, 295, 29, 5, 285],⟨areaIndex (3,7,8),true,(118849/1000000)⟩⟩, .regular ⟨.polynomial 5,[34, 298, 316, 306, 269],⟨areaIndex (0,3,4),true,(245469/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 299, 277, 307, 287],⟨areaIndex (2,4,5),true,(206123/1000000)⟩⟩, .regular ⟨.polynomial 18,[288, 271, 278, 308, 7],⟨areaIndex (3,4,5),false,(255993/500000)⟩⟩,
   .regular ⟨.polynomial 18,[289, 272, 8, 301, 309],⟨areaIndex (1,4,5),false,(120103/500000)⟩⟩, .regular ⟨.polynomial 35,[315, 295, 37, 300, 13],⟨areaIndex (1,4,8),true,(168213/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[311, 296, 9, 301, 14],⟨areaIndex (2,4,8),true,(27407/200000)⟩⟩, .regular ⟨.polynomial 19,[328, 4, 322, 32, 2],⟨areaIndex (0,2,5),true,(198707/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(198707/1000000)⟩, ⟨areaIndex (2,4,8),true,(27407/200000)⟩, ⟨areaIndex (1,4,8),true,(168213/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(120103/500000)⟩, ⟨areaIndex (3,4,5),false,(255993/500000)⟩, ⟨areaIndex (2,4,5),true,(206123/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(245469/500000)⟩, ⟨areaIndex (3,7,8),true,(118849/1000000)⟩, ⟨areaIndex (1,3,5),false,(805633/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(21801/50000)⟩, ⟨areaIndex (0,3,7),true,(102353/1000000)⟩, ⟨areaIndex (2,4,7),true,(68517/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[33, 305, 283, 9, 276],⟨areaIndex (1,3,5),true,(109721/250000)⟩⟩, .regular ⟨.polynomial 20,[37, 284, 314, 330, 7, 34, 9],⟨areaIndex (0,2,4),true,(308123/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[315, 25, 307, 33, 7, 318, 279],⟨areaIndex (1,4,7),true,(63997/200000)⟩⟩, .regular ⟨.polynomial 36,[334, 14, 9, 34, 333, 315, 296],⟨areaIndex (0,2,7),true,(50337/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 306, 327, 18, 4, 307, 280],⟨areaIndex (0,3,8),true,(123321/500000)⟩⟩, .regular ⟨.polynomial 22,[17, 307, 288, 19, 38, 308, 281],⟨areaIndex (1,3,8),true,(160441/500000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 16, 318],⟨areaIndex (0,2,3),true,(296027/1000000)⟩⟩, .regular ⟨.polynomial 31,[319, 314, 14],⟨areaIndex (2,3,8),true,(304849/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[311, 15, 306],⟨areaIndex (3,4,7),true,(304849/1000000)⟩⟩, .regular ⟨.polynomial 9,[26],⟨areaIndex (1,2,5),true,(307207/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15],⟨areaIndex (2,3,4),false,(793877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 308, 333, 40, 343, 32, 330],⟨areaIndex (1,2,7),true,(30313/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(30313/250000)⟩, ⟨areaIndex (2,3,4),false,(793877/1000000)⟩, ⟨areaIndex (1,2,5),true,(307207/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(304849/1000000)⟩, ⟨areaIndex (2,3,8),true,(304849/1000000)⟩, ⟨areaIndex (0,2,3),true,(296027/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(160441/500000)⟩, ⟨areaIndex (0,3,8),true,(123321/500000)⟩, ⟨areaIndex (0,2,7),true,(50337/500000)⟩,
   ⟨areaIndex (1,4,7),true,(63997/200000)⟩, ⟨areaIndex (0,2,4),true,(308123/1000000)⟩, ⟨areaIndex (1,3,5),true,(109721/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[305, 315, 14, 6, 328, 3],⟨areaIndex (3,7,8),true,(14881/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[305, 313, 327, 329, 33, 8, 31],⟨areaIndex (0,7,8),true,(32359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 5, 25, 326, 3],⟨areaIndex (3,4,7),false,(563843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[4, 318, 16, 7, 340, 310, 309],⟨areaIndex (0,8,9),false,(75013/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 319, 17, 8, 6, 15, 299],⟨areaIndex (1,5,8),true,(38187/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 320, 18, 9, 6],⟨areaIndex (2,3,8),false,(281921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 5, 325, 330, 350, 349, 38],⟨areaIndex (0,1,7),true,(105913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 6, 326, 331, 9, 18, 2],⟨areaIndex (1,5,7),true,(256381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[2, 7, 327, 332, 333, 21],⟨areaIndex (2,4,7),true,(13707/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[25, 320, 323, 324, 38, 33, 11],⟨areaIndex (1,2,8),true,(64209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[7, 320, 9, 325, 353, 352, 3],⟨areaIndex (0,1,8),true,(22639/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[8, 321, 10, 326, 336, 2],⟨areaIndex (2,4,8),true,(34269/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(34269/250000)⟩, ⟨areaIndex (0,1,8),true,(22639/200000)⟩, ⟨areaIndex (1,2,8),true,(64209/200000)⟩,
   ⟨areaIndex (2,4,7),true,(13707/100000)⟩, ⟨areaIndex (1,5,7),true,(256381/1000000)⟩, ⟨areaIndex (0,1,7),true,(105913/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(281921/500000)⟩, ⟨areaIndex (1,5,8),true,(38187/200000)⟩, ⟨areaIndex (0,8,9),false,(75013/100000)⟩,
   ⟨areaIndex (3,4,7),false,(563843/1000000)⟩, ⟨areaIndex (0,7,8),true,(32359/200000)⟩, ⟨areaIndex (3,7,8),true,(14881/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 12,[10, 346, 321],⟨areaIndex (0,8,9),true,(69559/200000)⟩⟩, .regular ⟨.polynomial 13,[13, 341, 337],⟨areaIndex (1,2,3),true,(76813/250000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 338, 5],⟨areaIndex (3,4,7),false,(563807/1000000)⟩⟩, .regular ⟨.polynomial 1,[16, 3, 330],⟨areaIndex (2,3,8),false,(563801/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[340, 335, 15],⟨areaIndex (2,3,8),true,(38131/125000)⟩⟩, .regular ⟨.polynomial 25,[332, 16, 327],⟨areaIndex (3,4,7),true,(38131/125000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 35, 20, 343, 307],⟨areaIndex (1,2,4),true,(383541/1000000)⟩⟩, .regular ⟨.polynomial 2,[344, 338, 343, 7, 3],⟨areaIndex (2,4,7),true,(137087/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[363, 2, 38, 348, 325],⟨areaIndex (0,3,7),true,(102589/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 338, 32, 346, 326],⟨areaIndex (2,3,5),true,(21821/50000)⟩⟩,
   .regular ⟨.polynomial 16,[327, 311, 8, 339, 347],⟨areaIndex (1,3,5),false,(161123/200000)⟩⟩, .regular ⟨.polynomial 26,[351, 338, 29, 5, 328],⟨areaIndex (3,7,8),true,(119119/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(119119/1000000)⟩, ⟨areaIndex (1,3,5),false,(161123/200000)⟩, ⟨areaIndex (2,3,5),true,(21821/50000)⟩,
   ⟨areaIndex (0,3,7),true,(102589/1000000)⟩, ⟨areaIndex (2,4,7),true,(137087/1000000)⟩, ⟨areaIndex (1,2,4),true,(383541/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(38131/125000)⟩, ⟨areaIndex (2,3,8),true,(38131/125000)⟩, ⟨areaIndex (2,3,8),false,(563801/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(563807/1000000)⟩, ⟨areaIndex (1,2,3),true,(76813/250000)⟩, ⟨areaIndex (0,8,9),true,(69559/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 5,[34, 341, 359, 349, 312],⟨areaIndex (0,3,4),true,(491857/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 342, 320, 350, 330],⟨areaIndex (2,4,5),true,(20617/100000)⟩⟩,
   .regular ⟨.polynomial 18,[331, 314, 321, 351, 7],⟨areaIndex (3,4,5),false,(511783/1000000)⟩⟩, .regular ⟨.polynomial 18,[332, 315, 8, 344, 352],⟨areaIndex (1,4,5),false,(48029/200000)⟩⟩,
   .regular ⟨.polynomial 35,[358, 338, 37, 343, 13],⟨areaIndex (1,4,8),true,(168373/1000000)⟩⟩, .regular ⟨.polynomial 6,[354, 339, 9, 344, 14],⟨areaIndex (2,4,8),true,(137087/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[371, 4, 365, 32, 2],⟨areaIndex (0,2,5),true,(198813/1000000)⟩⟩, .regular ⟨.polynomial 28,[33, 348, 326, 9, 319],⟨areaIndex (1,3,5),true,(219559/500000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 327, 357, 373, 7, 34, 9],⟨areaIndex (0,2,4),true,(154323/500000)⟩⟩, .regular ⟨.polynomial 34,[358, 25, 350, 33, 7, 361, 322],⟨areaIndex (1,4,7),true,(320293/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[377, 14, 9, 34, 376, 358, 339],⟨areaIndex (0,2,7),true,(3151/31250)⟩⟩, .regular ⟨.polynomial 21,[2, 349, 370, 18, 4, 350, 323],⟨areaIndex (0,3,8),true,(123469/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(123469/500000)⟩, ⟨areaIndex (0,2,7),true,(3151/31250)⟩, ⟨areaIndex (1,4,7),true,(320293/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(154323/500000)⟩, ⟨areaIndex (1,3,5),true,(219559/500000)⟩, ⟨areaIndex (0,2,5),true,(198813/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(137087/1000000)⟩, ⟨areaIndex (1,4,8),true,(168373/1000000)⟩, ⟨areaIndex (1,4,5),false,(48029/200000)⟩,
   ⟨areaIndex (3,4,5),false,(511783/1000000)⟩, ⟨areaIndex (2,4,5),true,(20617/100000)⟩, ⟨areaIndex (0,3,4),true,(491857/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 22,[17, 350, 331, 19, 38, 351, 324],⟨areaIndex (1,3,8),true,(321083/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 16, 361],⟨areaIndex (0,2,3),true,(296421/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[362, 357, 14],⟨areaIndex (2,3,8),true,(305119/1000000)⟩⟩, .regular ⟨.polynomial 32,[354, 15, 349],⟨areaIndex (3,4,7),true,(305119/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[26],⟨areaIndex (1,2,5),true,(76813/250000)⟩⟩, .regular ⟨.polynomial 11,[15],⟨areaIndex (2,3,4),false,(79383/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 351, 376, 40, 386, 32, 373],⟨areaIndex (1,2,7),true,(15159/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[348, 358, 14, 6, 371, 3],⟨areaIndex (3,7,8),true,(119213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[348, 356, 370, 372, 33, 8, 31],⟨areaIndex (0,7,8),true,(161853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 5, 25, 369, 3],⟨areaIndex (3,4,7),false,(563743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[4, 361, 16, 7, 383, 353, 352],⟨areaIndex (0,8,9),false,(187529/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 362, 17, 8, 6, 15, 342],⟨areaIndex (1,5,8),true,(191007/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(191007/1000000)⟩, ⟨areaIndex (0,8,9),false,(187529/250000)⟩, ⟨areaIndex (3,4,7),false,(563743/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(161853/1000000)⟩, ⟨areaIndex (3,7,8),true,(119213/1000000)⟩, ⟨areaIndex (1,2,7),true,(15159/125000)⟩,
   ⟨areaIndex (2,3,4),false,(79383/100000)⟩, ⟨areaIndex (1,2,5),true,(76813/250000)⟩, ⟨areaIndex (3,4,7),true,(305119/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(305119/1000000)⟩, ⟨areaIndex (0,2,3),true,(296421/1000000)⟩, ⟨areaIndex (1,3,8),true,(321083/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 363, 18, 9, 6],⟨areaIndex (2,3,8),false,(563743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 5, 368, 373, 8, 17, 1],⟨areaIndex (1,5,7),true,(256519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 6, 369, 374, 375, 20],⟨areaIndex (2,4,7),true,(137103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[24, 362, 365, 366, 37, 32, 10],⟨areaIndex (1,2,8),true,(64223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[6, 362, 8, 367, 377, 1],⟨areaIndex (2,4,8),true,(68553/500000)⟩⟩, .regular ⟨.polynomial 13,[10, 381, 377],⟨areaIndex (1,2,3),true,(38409/125000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 378, 3],⟨areaIndex (3,4,7),false,(563727/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 2, 370],⟨areaIndex (2,3,8),false,(140931/250000)⟩⟩,
   .regular ⟨.polynomial 24,[380, 375, 12],⟨areaIndex (2,3,8),true,(305213/1000000)⟩⟩, .regular ⟨.polynomial 25,[372, 13, 367],⟨areaIndex (3,4,7),true,(305213/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 32, 17, 383, 347],⟨areaIndex (1,2,4),true,(38361/100000)⟩⟩, .regular ⟨.polynomial 2,[384, 378, 383, 6, 3],⟨areaIndex (2,4,7),true,(137111/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(137111/1000000)⟩, ⟨areaIndex (1,2,4),true,(38361/100000)⟩, ⟨areaIndex (3,4,7),true,(305213/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(305213/1000000)⟩, ⟨areaIndex (2,3,8),false,(140931/250000)⟩, ⟨areaIndex (3,4,7),false,(563727/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(38409/125000)⟩, ⟨areaIndex (2,4,8),true,(68553/500000)⟩, ⟨areaIndex (1,2,8),true,(64223/200000)⟩,
   ⟨areaIndex (2,4,7),true,(137103/1000000)⟩, ⟨areaIndex (1,5,7),true,(256519/1000000)⟩, ⟨areaIndex (2,3,8),false,(563743/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 33,[403, 2, 35, 388, 365],⟨areaIndex (0,3,7),true,(12839/125000)⟩⟩, .regular ⟨.polynomial 16,[7, 378, 29, 386, 366],⟨areaIndex (2,3,5),true,(6822/15625)⟩⟩,
   .regular ⟨.polynomial 16,[367, 351, 8, 379, 387],⟨areaIndex (1,3,5),false,(805607/1000000)⟩⟩, .regular ⟨.polynomial 26,[391, 378, 26, 5, 368],⟨areaIndex (3,7,8),true,(119247/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[31, 381, 399, 389, 352],⟨areaIndex (0,3,4),true,(246167/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 382, 360, 390, 370],⟨areaIndex (2,4,5),true,(12887/62500)⟩⟩,
   .regular ⟨.polynomial 18,[371, 354, 361, 391, 7],⟨areaIndex (3,4,5),false,(511691/1000000)⟩⟩, .regular ⟨.polynomial 18,[372, 355, 8, 384, 392],⟨areaIndex (1,4,5),false,(240117/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[398, 378, 34, 383, 13],⟨areaIndex (1,4,8),true,(168447/1000000)⟩⟩, .regular ⟨.polynomial 6,[394, 379, 9, 384, 14],⟨areaIndex (2,4,8),true,(137111/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[411, 4, 405, 29, 2],⟨areaIndex (0,2,5),true,(99431/500000)⟩⟩, .regular ⟨.polynomial 37,[0, 388, 406, 9, 359],⟨areaIndex (0,3,5),true,(314009/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(314009/1000000)⟩, ⟨areaIndex (0,2,5),true,(99431/500000)⟩, ⟨areaIndex (2,4,8),true,(137111/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(168447/1000000)⟩, ⟨areaIndex (1,4,5),false,(240117/1000000)⟩, ⟨areaIndex (3,4,5),false,(511691/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(12887/62500)⟩, ⟨areaIndex (0,3,4),true,(246167/500000)⟩, ⟨areaIndex (3,7,8),true,(119247/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(805607/1000000)⟩, ⟨areaIndex (2,3,5),true,(6822/15625)⟩, ⟨areaIndex (0,3,7),true,(12839/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 20,[34, 367, 397, 413, 7, 31, 9],⟨areaIndex (0,2,4),true,(308913/1000000)⟩⟩, .regular ⟨.polynomial 34,[398, 23, 390, 30, 7, 401, 362],⟨areaIndex (1,4,7),true,(80109/250000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 388, 409, 17, 3, 389, 362],⟨areaIndex (0,3,8),true,(61771/250000)⟩⟩, .regular ⟨.polynomial 22,[16, 389, 370, 18, 34, 390, 363],⟨areaIndex (1,3,8),true,(160589/500000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 386, 406, 395, 17, 12, 34],⟨areaIndex (1,7,8),true,(4393/25000)⟩⟩, .regular ⟨.polynomial 39,[16, 411, 389],⟨areaIndex (0,3,9),true,(36089/125000)⟩⟩,
   .regular ⟨.polynomial 40,[383, 2, 393],⟨areaIndex (1,4,8),false,(480163/1000000)⟩⟩, .regular ⟨.polynomial 31,[403, 398, 15],⟨areaIndex (2,3,8),true,(305247/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[395, 16, 390],⟨areaIndex (3,4,7),true,(305247/1000000)⟩⟩, .regular ⟨.polynomial 9,[27],⟨areaIndex (1,2,5),true,(38409/125000)⟩⟩,
   .regular ⟨.polynomial 11,[16],⟨areaIndex (2,3,4),false,(49613/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[36, 392, 417, 38, 427, 31, 414],⟨areaIndex (1,2,7),true,(121281/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(121281/1000000)⟩, ⟨areaIndex (2,3,4),false,(49613/62500)⟩, ⟨areaIndex (1,2,5),true,(38409/125000)⟩,
   ⟨areaIndex (3,4,7),true,(305247/1000000)⟩, ⟨areaIndex (2,3,8),true,(305247/1000000)⟩, ⟨areaIndex (1,4,8),false,(480163/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(36089/125000)⟩, ⟨areaIndex (1,7,8),true,(4393/25000)⟩, ⟨areaIndex (1,3,8),true,(160589/500000)⟩,
   ⟨areaIndex (0,3,8),true,(61771/250000)⟩, ⟨areaIndex (1,4,7),true,(80109/250000)⟩, ⟨areaIndex (0,2,4),true,(308913/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[389, 399, 15, 8, 412, 3],⟨areaIndex (3,7,8),true,(119291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 4, 25, 409, 2],⟨areaIndex (3,4,7),false,(563697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 401, 16, 6, 3],⟨areaIndex (2,3,8),false,(563697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[0, 2, 406, 411, 412, 17],⟨areaIndex (2,4,7),true,(68559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[21, 399, 402, 403, 34, 29, 6],⟨areaIndex (1,2,8),true,(160573/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[3, 399, 4, 404, 414, 1],⟨areaIndex (2,4,8),true,(137119/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(137119/1000000)⟩, ⟨areaIndex (1,2,8),true,(160573/500000)⟩, ⟨areaIndex (2,4,7),true,(68559/500000)⟩,
   ⟨areaIndex (2,3,8),false,(563697/1000000)⟩, ⟨areaIndex (3,4,7),false,(563697/1000000)⟩, ⟨areaIndex (3,7,8),true,(119291/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(246167/500000)⟩,
   ⟨areaIndex (0,3,5),true,(314009/1000000)⟩, ⟨areaIndex (0,3,8),true,(61771/250000)⟩, ⟨areaIndex (0,3,9),true,(36089/125000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(38409/125000)⟩,
   ⟨areaIndex (1,2,4),true,(38361/100000)⟩, ⟨areaIndex (1,2,7),true,(121281/1000000)⟩, ⟨areaIndex (1,2,8),true,(160573/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),false,(805607/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(80109/250000)⟩, ⟨areaIndex (1,4,8),false,(480163/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4393/25000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(305247/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,4,7),true,(68559/500000)⟩, ⟨areaIndex (2,4,8),true,(137119/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(305247/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage0
