module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmStage0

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
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,5),false,(299233/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(440635670699/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440635670699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94218092377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 7 2 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 2 3 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,4,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,8,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (1,2,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,3,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (3,4,7) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 5 2 4 7 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 1 2 3 4

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 26, 22],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 1,[2, 22, 17],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 30, 46, 37, 11],⟨areaIndex (1,2,4),true,(66447/500000)⟩⟩, .regular ⟨.polynomial 3,[52, 30, 46, 38, 12],⟨areaIndex (1,2,5),true,(2567/25000)⟩⟩,
   .regular ⟨.polynomial 4,[32, 24, 30, 25, 2],⟨areaIndex (2,4,7),true,(107071/1000000)⟩⟩, .regular ⟨.polynomial 5,[33, 20, 30, 23, 5],⟨areaIndex (3,4,8),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 23, 39, 1, 7],⟨areaIndex (1,4,7),true,(32231/250000)⟩⟩, .regular ⟨.polynomial 7,[40, 18, 0, 1, 6],⟨areaIndex (1,4,8),true,(113017/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 19, 3, 2, 7],⟨areaIndex (2,4,8),true,(1091/10000)⟩⟩, .regular ⟨.polynomial 9,[55, 36, 51, 5, 13],⟨areaIndex (0,2,5),true,(47057/500000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 21, 25, 5, 35, 22, 9],⟨areaIndex (2,5,8),true,(146943/1000000)⟩⟩, .regular ⟨.polynomial 11,[29, 31, 34, 25, 38, 22, 12],⟨areaIndex (5,7,8),true,(95469/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(95469/1000000)⟩, ⟨areaIndex (2,5,8),true,(146943/1000000)⟩, ⟨areaIndex (0,2,5),true,(47057/500000)⟩,
   ⟨areaIndex (2,4,8),true,(1091/10000)⟩, ⟨areaIndex (1,4,8),true,(113017/1000000)⟩, ⟨areaIndex (1,4,7),true,(32231/250000)⟩,
   ⟨areaIndex (3,4,8),true,(93731/1000000)⟩, ⟨areaIndex (2,4,7),true,(107071/1000000)⟩, ⟨areaIndex (1,2,5),true,(2567/25000)⟩,
   ⟨areaIndex (1,2,4),true,(66447/500000)⟩, ⟨areaIndex (2,3,8),false,(170893/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[13, 38, 7],⟨areaIndex (3,4,7),false,(669501/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 4, 7],⟨areaIndex (2,3,8),false,(666741/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 28, 25],⟨areaIndex (3,4,7),true,(279731/1000000)⟩⟩, .regular ⟨.polynomial 15,[50],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[34],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[25, 30, 54, 58, 66, 52, 51],⟨areaIndex (1,2,7),true,(57487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[25, 44, 50, 0, 64, 8, 60],⟨areaIndex (0,5,7),true,(123963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[22, 32, 48, 51, 64, 59, 55],⟨areaIndex (0,7,8),true,(11757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[21, 5, 15, 46, 3, 38],⟨areaIndex (3,5,7),false,(172093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[22, 15, 12, 46, 70, 69, 68],⟨areaIndex (0,1,8),true,(104351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[5, 37, 11, 47, 28, 27, 52],⟨areaIndex (1,4,8),false,(574621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[6, 38, 12, 48, 51, 41],⟨areaIndex (3,4,8),true,(99767/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(99767/1000000)⟩, ⟨areaIndex (1,4,8),false,(574621/1000000)⟩, ⟨areaIndex (0,1,8),true,(104351/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(172093/250000)⟩, ⟨areaIndex (0,7,8),true,(11757/100000)⟩, ⟨areaIndex (0,5,7),true,(123963/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(57487/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279731/1000000)⟩, ⟨areaIndex (2,3,8),false,(666741/1000000)⟩, ⟨areaIndex (3,4,7),false,(669501/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 38, 44, 50, 73, 72, 2],⟨areaIndex (0,1,7),true,(102687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[11, 39, 45, 51, 22, 58, 17],⟨areaIndex (1,4,7),true,(197771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[12, 40, 46, 52, 54, 17],⟨areaIndex (2,4,7),true,(112019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[13, 41, 47, 53, 54, 16],⟨areaIndex (2,5,7),true,(58649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[15, 39, 42, 4, 76, 75, 3],⟨areaIndex (0,1,8),true,(1716/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[16, 40, 43, 5, 71, 67, 10],⟨areaIndex (0,5,8),true,(123451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[17, 41, 44, 6, 58, 3],⟨areaIndex (2,4,8),true,(22619/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[18, 42, 45, 7, 58, 54, 3],⟨areaIndex (2,5,8),true,(189119/1000000)⟩⟩,
   .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [16, 34] ⟨areaIndex (1,2,4),true,(62221/250000)⟩, .regular ⟨.polynomial 18,[53, 21],⟨areaIndex (2,3,5),true,(695319/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[74, 4, 49],⟨areaIndex (0,3,5),true,(309451/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 72, 45],⟨areaIndex (0,8,9),true,(30357/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(30357/100000)⟩, ⟨areaIndex (0,3,5),true,(309451/1000000)⟩, ⟨areaIndex (2,3,5),true,(695319/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(62221/250000)⟩, ⟨areaIndex (2,5,8),true,(189119/1000000)⟩, ⟨areaIndex (2,4,8),true,(22619/200000)⟩,
   ⟨areaIndex (0,5,8),true,(123451/1000000)⟩, ⟨areaIndex (0,1,8),true,(1716/15625)⟩, ⟨areaIndex (2,5,7),true,(58649/500000)⟩,
   ⟨areaIndex (2,4,7),true,(112019/1000000)⟩, ⟨areaIndex (1,4,7),true,(197771/1000000)⟩, ⟨areaIndex (0,1,7),true,(102687/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[18, 68, 62],⟨areaIndex (1,2,3),true,(150487/500000)⟩⟩, .regular ⟨.polynomial 0,[38, 63, 10],⟨areaIndex (3,4,7),false,(664553/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 6, 53],⟨areaIndex (2,3,8),false,(624881/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 53, 50],⟨areaIndex (3,4,7),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 60, 66, 9, 1],⟨areaIndex (2,4,7),true,(60059/500000)⟩⟩, .regular ⟨.polynomial 24,[7, 61, 67, 9, 2],⟨areaIndex (2,5,7),true,(131629/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 60, 72, 70, 47],⟨areaIndex (2,4,5),true,(107871/1000000)⟩⟩, .regular ⟨.polynomial 7,[76, 54, 17, 19, 5],⟨areaIndex (1,4,8),true,(63879/500000)⟩⟩,
   .regular ⟨.polynomial 9,[90, 10, 9, 28, 48],⟨areaIndex (0,2,5),true,(61/400)⟩⟩, .regular ⟨.polynomial 26,[4, 60, 56, 11, 65, 63, 24],⟨areaIndex (2,4,8),true,(122731/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[64, 66, 3, 60, 12, 57, 47],⟨areaIndex (5,7,8),true,(47923/500000)⟩⟩, .regular ⟨.polynomial 12,[48, 73, 6],⟨areaIndex (3,4,7),false,(328227/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(328227/500000)⟩, ⟨areaIndex (5,7,8),true,(47923/500000)⟩, ⟨areaIndex (2,4,8),true,(122731/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(61/400)⟩, ⟨areaIndex (1,4,8),true,(63879/500000)⟩, ⟨areaIndex (2,4,5),true,(107871/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(131629/1000000)⟩, ⟨areaIndex (2,4,7),true,(60059/500000)⟩, ⟨areaIndex (3,4,7),true,(285767/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(624881/1000000)⟩, ⟨areaIndex (3,4,7),false,(664553/1000000)⟩, ⟨areaIndex (1,2,3),true,(150487/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 15,[11],⟨areaIndex (1,2,5),true,(150487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[57, 62, 86, 90, 98, 12, 83],⟨areaIndex (1,2,7),true,(11757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[53, 63, 79, 82, 21, 90, 14],⟨areaIndex (0,7,8),true,(61519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[52, 11, 10, 77, 34, 69],⟨areaIndex (3,5,7),false,(674763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[53, 28, 6, 77, 7, 17, 90],⟨areaIndex (0,5,8),true,(16297/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[14, 67, 73, 79, 102, 101, 24],⟨areaIndex (0,1,7),true,(2083/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[15, 68, 74, 80, 9, 19, 1],⟨areaIndex (0,5,7),true,(501/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[16, 69, 75, 81, 22, 88, 11],⟨areaIndex (1,4,7),true,(28883/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[17, 70, 76, 82, 84, 10],⟨areaIndex (2,4,7),true,(7597/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[9, 68, 71, 33, 105, 104, 3],⟨areaIndex (0,1,8),true,(22203/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[10, 69, 72, 34, 23, 96, 3],⟨areaIndex (0,5,8),true,(26779/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[11, 70, 73, 35, 25, 16, 17],⟨areaIndex (2,5,8),true,(38941/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(38941/200000)⟩, ⟨areaIndex (0,5,8),true,(26779/200000)⟩, ⟨areaIndex (0,1,8),true,(22203/200000)⟩,
   ⟨areaIndex (2,4,7),true,(7597/62500)⟩, ⟨areaIndex (1,4,7),true,(28883/125000)⟩, ⟨areaIndex (0,5,7),true,(501/3125)⟩,
   ⟨areaIndex (0,1,7),true,(2083/20000)⟩, ⟨areaIndex (0,5,8),true,(16297/125000)⟩, ⟨areaIndex (3,5,7),false,(674763/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(61519/500000)⟩, ⟨areaIndex (1,2,7),true,(11757/100000)⟩, ⟨areaIndex (1,2,5),true,(150487/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [11, 62] ⟨areaIndex (1,2,4),true,(134243/500000)⟩, .regular ⟨.polynomial 18,[81, 14],⟨areaIndex (2,3,5),true,(43481/62500)⟩⟩,
   .regular ⟨.polynomial 19,[102, 3, 77],⟨areaIndex (0,3,5),true,(63979/200000)⟩⟩, .regular ⟨.polynomial 20,[12, 100, 73],⟨areaIndex (0,8,9),true,(154519/500000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 96, 90],⟨areaIndex (1,2,3),true,(30357/100000)⟩⟩, .regular ⟨.polynomial 0,[66, 91, 8],⟨areaIndex (3,4,7),false,(32751/50000)⟩⟩,
   .regular ⟨.polynomial 22,[49, 6, 81],⟨areaIndex (2,3,8),false,(123859/200000)⟩⟩, .regular ⟨.polynomial 4,[95, 87, 93, 21, 0],⟨areaIndex (2,4,7),true,(122649/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 88, 94, 8, 1],⟨areaIndex (2,5,7),true,(8357/62500)⟩⟩, .regular ⟨.polynomial 25,[8, 87, 99, 97, 74],⟨areaIndex (2,4,5),true,(109909/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[103, 81, 14, 46, 4],⟨areaIndex (1,4,8),true,(4209/31250)⟩⟩, .regular ⟨.polynomial 9,[117, 9, 8, 22, 75],⟨areaIndex (0,2,5),true,(162577/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(162577/1000000)⟩, ⟨areaIndex (1,4,8),true,(4209/31250)⟩, ⟨areaIndex (2,4,5),true,(109909/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(8357/62500)⟩, ⟨areaIndex (2,4,7),true,(122649/1000000)⟩, ⟨areaIndex (2,3,8),false,(123859/200000)⟩,
   ⟨areaIndex (3,4,7),false,(32751/50000)⟩, ⟨areaIndex (1,2,3),true,(30357/100000)⟩, ⟨areaIndex (0,8,9),true,(154519/500000)⟩,
   ⟨areaIndex (0,3,5),true,(63979/200000)⟩, ⟨areaIndex (2,3,5),true,(43481/62500)⟩, ⟨areaIndex (1,2,4),true,(134243/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[4, 87, 83, 10, 92, 90, 20],⟨areaIndex (2,4,8),true,(125607/1000000)⟩⟩, .regular ⟨.polynomial 11,[91, 93, 3, 87, 11, 84, 74],⟨areaIndex (5,7,8),true,(19221/200000)⟩⟩,
   .regular ⟨.polynomial 12,[75, 100, 6],⟨areaIndex (3,4,7),false,(653923/1000000)⟩⟩, .regular ⟨.polynomial 15,[10],⟨areaIndex (1,2,5),true,(30357/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[84, 89, 113, 117, 125, 11, 110],⟨areaIndex (1,2,7),true,(117877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[80, 90, 106, 109, 19, 117, 13],⟨areaIndex (0,7,8),true,(61959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[79, 38, 10, 104, 61, 96],⟨areaIndex (3,5,7),false,(672123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 93, 99, 105, 128, 127, 21],⟨areaIndex (0,1,7),true,(10443/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[13, 94, 100, 106, 8, 17, 21],⟨areaIndex (0,5,7),true,(166133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 95, 101, 107, 20, 114, 10],⟨areaIndex (1,4,7),true,(239789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[15, 96, 102, 108, 110, 9],⟨areaIndex (2,4,7),true,(123081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[8, 94, 97, 59, 131, 130, 3],⟨areaIndex (0,1,8),true,(55621/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(55621/500000)⟩, ⟨areaIndex (2,4,7),true,(123081/1000000)⟩, ⟨areaIndex (1,4,7),true,(239789/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(166133/1000000)⟩, ⟨areaIndex (0,1,7),true,(10443/100000)⟩, ⟨areaIndex (3,5,7),false,(672123/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(61959/500000)⟩, ⟨areaIndex (1,2,7),true,(117877/1000000)⟩, ⟨areaIndex (1,2,5),true,(30357/100000)⟩,
   ⟨areaIndex (3,4,7),false,(653923/1000000)⟩, ⟨areaIndex (5,7,8),true,(19221/200000)⟩, ⟨areaIndex (2,4,8),true,(125607/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[9, 95, 98, 60, 21, 122, 3],⟨areaIndex (0,5,8),true,(68213/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[10, 96, 99, 61, 23, 15, 16],⟨areaIndex (2,5,8),true,(3937/20000)⟩⟩,
   .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [10, 88] ⟨areaIndex (1,2,4),true,(135401/500000)⟩, .regular ⟨.polynomial 18,[107, 13],⟨areaIndex (2,3,5),true,(139191/200000)⟩⟩,
   .regular ⟨.polynomial 19,[128, 3, 103],⟨areaIndex (0,3,5),true,(161213/500000)⟩⟩, .regular ⟨.polynomial 20,[11, 126, 99],⟨areaIndex (0,8,9),true,(154959/500000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 122, 116],⟨areaIndex (1,2,3),true,(303877/1000000)⟩⟩, .regular ⟨.polynomial 0,[92, 117, 8],⟨areaIndex (3,4,7),false,(653491/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[75, 6, 107],⟨areaIndex (2,3,8),false,(12343/20000)⟩⟩, .regular ⟨.polynomial 4,[121, 113, 119, 20, 0],⟨areaIndex (2,4,7),true,(30877/250000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 114, 120, 8, 1],⟨areaIndex (2,5,7),true,(134539/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 113, 125, 123, 100],⟨areaIndex (2,4,5),true,(2203/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(2203/20000)⟩, ⟨areaIndex (2,5,7),true,(134539/1000000)⟩, ⟨areaIndex (2,4,7),true,(30877/250000)⟩,
   ⟨areaIndex (2,3,8),false,(12343/20000)⟩, ⟨areaIndex (3,4,7),false,(653491/1000000)⟩, ⟨areaIndex (1,2,3),true,(303877/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(154959/500000)⟩, ⟨areaIndex (0,3,5),true,(161213/500000)⟩, ⟨areaIndex (2,3,5),true,(139191/200000)⟩,
   ⟨areaIndex (1,2,4),true,(135401/500000)⟩, ⟨areaIndex (2,5,8),true,(3937/20000)⟩, ⟨areaIndex (0,5,8),true,(68213/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 7,[129, 107, 14, 72, 4],⟨areaIndex (1,4,8),true,(8521/62500)⟩⟩, .regular ⟨.polynomial 9,[143, 9, 8, 21, 101],⟨areaIndex (0,2,5),true,(20527/125000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 113, 109, 10, 118, 116, 19],⟨areaIndex (2,4,8),true,(25251/200000)⟩⟩, .regular ⟨.polynomial 11,[117, 119, 3, 113, 11, 110, 100],⟨areaIndex (5,7,8),true,(48079/500000)⟩⟩,
   .regular ⟨.polynomial 12,[101, 126, 6],⟨areaIndex (3,4,7),false,(81633/125000)⟩⟩, .regular ⟨.polynomial 15,[10],⟨areaIndex (1,2,5),true,(303877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[110, 115, 139, 143, 151, 11, 136],⟨areaIndex (1,2,7),true,(117913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[106, 116, 132, 135, 19, 143, 13],⟨areaIndex (0,7,8),true,(3877/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[105, 64, 10, 130, 87, 122],⟨areaIndex (3,5,7),false,(671227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 119, 125, 131, 154, 153, 21],⟨areaIndex (0,1,7),true,(13063/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[13, 120, 126, 132, 8, 17, 21],⟨areaIndex (0,5,7),true,(84321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 121, 127, 133, 20, 140, 10],⟨areaIndex (1,4,7),true,(120827/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(120827/500000)⟩, ⟨areaIndex (0,5,7),true,(84321/500000)⟩, ⟨areaIndex (0,1,7),true,(13063/125000)⟩,
   ⟨areaIndex (3,5,7),false,(671227/1000000)⟩, ⟨areaIndex (0,7,8),true,(3877/31250)⟩, ⟨areaIndex (1,2,7),true,(117913/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(303877/1000000)⟩, ⟨areaIndex (3,4,7),false,(81633/125000)⟩, ⟨areaIndex (5,7,8),true,(48079/500000)⟩,
   ⟨areaIndex (2,4,8),true,(25251/200000)⟩, ⟨areaIndex (0,2,5),true,(20527/125000)⟩, ⟨areaIndex (1,4,8),true,(8521/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[15, 122, 128, 134, 136, 9],⟨areaIndex (2,4,7),true,(61803/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[8, 120, 123, 85, 157, 156, 3],⟨areaIndex (0,1,8),true,(13913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[9, 121, 124, 86, 21, 148, 3],⟨areaIndex (0,5,8),true,(137227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[10, 122, 125, 87, 23, 15, 16],⟨areaIndex (2,5,8),true,(197297/1000000)⟩⟩,
   .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [10, 114] ⟨areaIndex (1,2,4),true,(67769/250000)⟩, .regular ⟨.polynomial 18,[133, 13],⟨areaIndex (2,3,5),true,(87001/125000)⟩⟩,
   .regular ⟨.polynomial 19,[154, 3, 129],⟨areaIndex (0,3,5),true,(323227/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 152, 125],⟨areaIndex (0,8,9),true,(19379/62500)⟩⟩,
   .regular ⟨.polynomial 21,[13, 148, 142],⟨areaIndex (1,2,3),true,(303913/1000000)⟩⟩, .regular ⟨.polynomial 0,[118, 143, 8],⟨areaIndex (3,4,7),false,(326483/500000)⟩⟩,
   .regular ⟨.polynomial 22,[101, 6, 133],⟨areaIndex (2,3,8),false,(616703/1000000)⟩⟩, .regular ⟨.polynomial 4,[147, 139, 145, 20, 0],⟨areaIndex (2,4,7),true,(7731/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(7731/62500)⟩, ⟨areaIndex (2,3,8),false,(616703/1000000)⟩, ⟨areaIndex (3,4,7),false,(326483/500000)⟩,
   ⟨areaIndex (1,2,3),true,(303913/1000000)⟩, ⟨areaIndex (0,8,9),true,(19379/62500)⟩, ⟨areaIndex (0,3,5),true,(323227/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(87001/125000)⟩, ⟨areaIndex (1,2,4),true,(67769/250000)⟩, ⟨areaIndex (2,5,8),true,(197297/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(137227/1000000)⟩, ⟨areaIndex (0,1,8),true,(13913/125000)⟩, ⟨areaIndex (2,4,7),true,(61803/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[6, 140, 146, 8, 1],⟨areaIndex (2,5,7),true,(16839/125000)⟩⟩, .regular ⟨.polynomial 25,[8, 139, 151, 149, 126],⟨areaIndex (2,4,5),true,(55089/500000)⟩⟩,
   .regular ⟨.polynomial 7,[155, 133, 14, 98, 4],⟨areaIndex (1,4,8),true,(13673/100000)⟩⟩, .regular ⟨.polynomial 9,[169, 9, 8, 21, 127],⟨areaIndex (0,2,5),true,(164567/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 139, 135, 10, 144, 142, 19],⟨areaIndex (2,4,8),true,(126457/1000000)⟩⟩, .regular ⟨.polynomial 11,[143, 145, 3, 139, 11, 136, 126],⟨areaIndex (5,7,8),true,(96167/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[127, 152, 6],⟨areaIndex (3,4,7),false,(163219/250000)⟩⟩, .regular ⟨.polynomial 15,[10],⟨areaIndex (1,2,5),true,(303913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[136, 141, 165, 169, 177, 11, 162],⟨areaIndex (1,2,7),true,(117917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[132, 142, 158, 161, 19, 169, 13],⟨areaIndex (0,7,8),true,(31023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[131, 90, 10, 156, 113, 148],⟨areaIndex (3,5,7),false,(671031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 145, 151, 157, 180, 179, 21],⟨areaIndex (0,1,7),true,(104521/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(104521/1000000)⟩, ⟨areaIndex (3,5,7),false,(671031/1000000)⟩, ⟨areaIndex (0,7,8),true,(31023/250000)⟩,
   ⟨areaIndex (1,2,7),true,(117917/1000000)⟩, ⟨areaIndex (1,2,5),true,(303913/1000000)⟩, ⟨areaIndex (3,4,7),false,(163219/250000)⟩,
   ⟨areaIndex (5,7,8),true,(96167/1000000)⟩, ⟨areaIndex (2,4,8),true,(126457/1000000)⟩, ⟨areaIndex (0,2,5),true,(164567/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(13673/100000)⟩, ⟨areaIndex (2,4,5),true,(55089/500000)⟩, ⟨areaIndex (2,5,7),true,(16839/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[13, 146, 152, 158, 8, 17, 21],⟨areaIndex (0,5,7),true,(169399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 147, 153, 159, 20, 166, 10],⟨areaIndex (1,4,7),true,(242047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[15, 148, 154, 160, 162, 9],⟨areaIndex (2,4,7),true,(61863/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[8, 146, 149, 111, 183, 182, 3],⟨areaIndex (0,1,8),true,(55659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[9, 147, 150, 112, 21, 174, 3],⟨areaIndex (0,5,8),true,(137469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[10, 148, 151, 113, 23, 15, 16],⟨areaIndex (2,5,8),true,(3084/15625)⟩⟩,
   .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [10, 140] ⟨areaIndex (1,2,4),true,(67777/250000)⟩, .regular ⟨.polynomial 18,[159, 13],⟨areaIndex (2,3,5),true,(696017/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[180, 3, 155],⟨areaIndex (0,3,5),true,(323469/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 178, 151],⟨areaIndex (0,8,9),true,(77523/250000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 174, 168],⟨areaIndex (1,2,3),true,(303917/1000000)⟩⟩, .regular ⟨.polynomial 0,[144, 169, 8],⟨areaIndex (3,4,7),false,(326423/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(326423/500000)⟩, ⟨areaIndex (1,2,3),true,(303917/1000000)⟩, ⟨areaIndex (0,8,9),true,(77523/250000)⟩,
   ⟨areaIndex (0,3,5),true,(323469/1000000)⟩, ⟨areaIndex (2,3,5),true,(696017/1000000)⟩, ⟨areaIndex (1,2,4),true,(67777/250000)⟩,
   ⟨areaIndex (2,5,8),true,(3084/15625)⟩, ⟨areaIndex (0,5,8),true,(137469/1000000)⟩, ⟨areaIndex (0,1,8),true,(55659/500000)⟩,
   ⟨areaIndex (2,4,7),true,(61863/500000)⟩, ⟨areaIndex (1,4,7),true,(242047/1000000)⟩, ⟨areaIndex (0,5,7),true,(169399/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[127, 6, 159],⟨areaIndex (2,3,8),false,(38539/62500)⟩⟩, .regular ⟨.polynomial 4,[173, 165, 171, 20, 0],⟨areaIndex (2,4,7),true,(61871/500000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 166, 172, 8, 1],⟨areaIndex (2,5,7),true,(67371/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 165, 177, 175, 152],⟨areaIndex (2,4,5),true,(55091/500000)⟩⟩,
   .regular ⟨.polynomial 7,[181, 159, 14, 124, 4],⟨areaIndex (1,4,8),true,(27363/200000)⟩⟩, .regular ⟨.polynomial 9,[195, 9, 8, 21, 153],⟨areaIndex (0,2,5),true,(164653/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 165, 161, 10, 170, 168, 19],⟨areaIndex (2,4,8),true,(126501/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 162, 184, 171, 12, 165, 152],⟨areaIndex (1,7,8),true,(27289/200000)⟩⟩,
   .regular ⟨.polynomial 11,[170, 172, 4, 166, 12, 163, 153],⟨areaIndex (5,7,8),true,(12021/125000)⟩⟩, .regular ⟨.polynomial 28,[1, 182, 163],⟨areaIndex (1,8,9),true,(64489/200000)⟩⟩,
   .regular ⟨.polynomial 12,[155, 180, 8],⟨areaIndex (3,4,7),false,(65283/100000)⟩⟩, .regular ⟨.polynomial 15,[12],⟨areaIndex (1,2,5),true,(303917/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(303917/1000000)⟩, ⟨areaIndex (3,4,7),false,(65283/100000)⟩, ⟨areaIndex (1,8,9),true,(64489/200000)⟩,
   ⟨areaIndex (5,7,8),true,(12021/125000)⟩, ⟨areaIndex (1,7,8),true,(27289/200000)⟩, ⟨areaIndex (2,4,8),true,(126501/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(164653/1000000)⟩, ⟨areaIndex (1,4,8),true,(27363/200000)⟩, ⟨areaIndex (2,4,5),true,(55091/500000)⟩,
   ⟨areaIndex (2,5,7),true,(67371/500000)⟩, ⟨areaIndex (2,4,7),true,(61871/500000)⟩, ⟨areaIndex (2,3,8),false,(38539/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[164, 169, 193, 197, 205, 13, 190],⟨areaIndex (1,2,7),true,(58959/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[160, 170, 186, 189, 21, 197, 15],⟨areaIndex (0,7,8),true,(124097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[159, 118, 12, 184, 141, 176],⟨areaIndex (3,5,7),false,(670983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[14, 173, 179, 185, 208, 207, 23],⟨areaIndex (0,1,7),true,(4181/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[15, 174, 180, 186, 10, 19, 23],⟨areaIndex (0,5,7),true,(169621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[16, 175, 181, 187, 22, 194, 12],⟨areaIndex (1,4,7),true,(1937/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[17, 176, 182, 188, 190, 11],⟨areaIndex (2,4,7),true,(30937/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[8, 174, 177, 139, 211, 210, 3],⟨areaIndex (0,1,8),true,(111321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[9, 175, 178, 140, 23, 202, 3],⟨areaIndex (0,5,8),true,(137541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[10, 176, 179, 141, 25, 17, 18],⟨areaIndex (2,5,8),true,(197391/1000000)⟩⟩,
   .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [10, 168] ⟨areaIndex (1,2,4),true,(33889/125000)⟩, .regular ⟨.polynomial 18,[187, 14],⟨areaIndex (2,3,5),true,(348009/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(348009/500000)⟩, ⟨areaIndex (1,2,4),true,(33889/125000)⟩, ⟨areaIndex (2,5,8),true,(197391/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(137541/1000000)⟩, ⟨areaIndex (0,1,8),true,(111321/1000000)⟩, ⟨areaIndex (2,4,7),true,(30937/250000)⟩,
   ⟨areaIndex (1,4,7),true,(1937/8000)⟩, ⟨areaIndex (0,5,7),true,(169621/1000000)⟩, ⟨areaIndex (0,1,7),true,(4181/40000)⟩,
   ⟨areaIndex (3,5,7),false,(670983/1000000)⟩, ⟨areaIndex (0,7,8),true,(124097/1000000)⟩, ⟨areaIndex (1,2,7),true,(58959/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 19,[208, 3, 183],⟨areaIndex (0,3,5),true,(323541/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 206, 179],⟨areaIndex (0,8,9),true,(310097/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 202, 196],⟨areaIndex (1,2,3),true,(151959/500000)⟩⟩, .regular ⟨.polynomial 0,[172, 197, 8],⟨areaIndex (3,4,7),false,(81603/125000)⟩⟩,
   .regular ⟨.polynomial 22,[155, 6, 187],⟨areaIndex (2,3,8),false,(616609/1000000)⟩⟩, .regular ⟨.polynomial 4,[201, 193, 199, 22, 0],⟨areaIndex (2,4,7),true,(123751/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 194, 200, 8, 1],⟨areaIndex (2,5,7),true,(33687/250000)⟩⟩, .regular ⟨.polynomial 7,[208, 186, 13, 151, 3],⟨areaIndex (1,4,8),true,(2138/15625)⟩⟩,
   .regular ⟨.polynomial 9,[222, 8, 7, 20, 180],⟨areaIndex (0,2,5),true,(164677/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 192, 188, 9, 197, 195, 18],⟨areaIndex (2,4,8),true,(7907/62500)⟩⟩,
   .regular ⟨.polynomial 12,[179, 204, 4],⟨areaIndex (3,4,7),false,(652821/1000000)⟩⟩, .regular ⟨.polynomial 15,[8],⟨areaIndex (1,2,5),true,(151959/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(151959/500000)⟩, ⟨areaIndex (3,4,7),false,(652821/1000000)⟩, ⟨areaIndex (2,4,8),true,(7907/62500)⟩,
   ⟨areaIndex (0,2,5),true,(164677/1000000)⟩, ⟨areaIndex (1,4,8),true,(2138/15625)⟩, ⟨areaIndex (2,5,7),true,(33687/250000)⟩,
   ⟨areaIndex (2,4,7),true,(123751/1000000)⟩, ⟨areaIndex (2,3,8),false,(616609/1000000)⟩, ⟨areaIndex (3,4,7),false,(81603/125000)⟩,
   ⟨areaIndex (1,2,3),true,(151959/500000)⟩, ⟨areaIndex (0,8,9),true,(310097/1000000)⟩, ⟨areaIndex (0,3,5),true,(323541/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 16,[12],⟨areaIndex (3,4,5),false,(151991/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[184, 194, 210, 213, 17, 221, 11],⟨areaIndex (0,7,8),true,(62049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[183, 142, 8, 208, 165, 200],⟨areaIndex (3,5,7),false,(335487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[10, 197, 203, 209, 6, 14, 18],⟨areaIndex (0,5,7),true,(169687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[11, 198, 204, 210, 17, 217, 8],⟨areaIndex (1,4,7),true,(12107/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 196, 199, 161, 16, 223, 1],⟨areaIndex (0,5,8),true,(68781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[7, 197, 200, 162, 219, 1],⟨areaIndex (1,4,8),true,(27367/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[8, 198, 201, 163, 19, 39, 12],⟨areaIndex (2,5,8),true,(197393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 35, 202, 203, 17, 8, 31],⟨areaIndex (1,2,8),true,(170357/1000000)⟩⟩, .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [9, 191] ⟨areaIndex (1,2,4),true,(271113/1000000)⟩,
   .regular ⟨.polynomial 19,[230, 4, 205],⟨areaIndex (0,3,5),true,(161781/500000)⟩⟩, .regular ⟨.polynomial 20,[9, 228, 201],⟨areaIndex (0,8,9),true,(155049/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(155049/500000)⟩, ⟨areaIndex (0,3,5),true,(161781/500000)⟩, ⟨areaIndex (1,2,4),true,(271113/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(170357/1000000)⟩, ⟨areaIndex (2,5,8),true,(197393/1000000)⟩, ⟨areaIndex (1,4,8),true,(27367/200000)⟩,
   ⟨areaIndex (0,5,8),true,(68781/500000)⟩, ⟨areaIndex (1,4,7),true,(12107/50000)⟩, ⟨areaIndex (0,5,7),true,(169687/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(335487/500000)⟩, ⟨areaIndex (0,7,8),true,(62049/500000)⟩, ⟨areaIndex (3,4,5),false,(151991/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[175, 4, 207],⟨areaIndex (2,3,8),false,(616607/1000000)⟩⟩, .regular ⟨.polynomial 4,[221, 213, 219, 15, 0],⟨areaIndex (2,4,7),true,(61877/500000)⟩⟩,
   .regular ⟨.polynomial 24,[26, 214, 220, 6, 1],⟨areaIndex (2,5,7),true,(134749/1000000)⟩⟩, .regular ⟨.polynomial 9,[241, 27, 4, 15, 199],⟨areaIndex (0,2,5),true,(41171/250000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 211, 207, 28, 216, 214, 13],⟨areaIndex (2,4,8),true,(63257/500000)⟩⟩, .regular ⟨.polynomial 12,[198, 223, 3],⟨areaIndex (3,4,7),false,(326409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 212, 218, 224, 2, 7, 12],⟨areaIndex (0,5,7),true,(84853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 213, 219, 225, 9, 232, 12],⟨areaIndex (1,4,7),true,(121071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 211, 214, 176, 9, 238, 1],⟨areaIndex (0,5,8),true,(4299/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 212, 215, 177, 234, 1],⟨areaIndex (1,4,8),true,(34209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[4, 213, 216, 178, 34, 54, 7],⟨areaIndex (2,5,8),true,(98697/500000)⟩⟩, .regular ⟨.polynomial 19,[243, 2, 218],⟨areaIndex (0,3,5),true,(20223/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(20223/62500)⟩, ⟨areaIndex (2,5,8),true,(98697/500000)⟩, ⟨areaIndex (1,4,8),true,(34209/250000)⟩,
   ⟨areaIndex (0,5,8),true,(4299/31250)⟩, ⟨areaIndex (1,4,7),true,(121071/500000)⟩, ⟨areaIndex (0,5,7),true,(84853/500000)⟩,
   ⟨areaIndex (3,4,7),false,(326409/500000)⟩, ⟨areaIndex (2,4,8),true,(63257/500000)⟩, ⟨areaIndex (0,2,5),true,(41171/250000)⟩,
   ⟨areaIndex (2,5,7),true,(134749/1000000)⟩, ⟨areaIndex (2,4,7),true,(61877/500000)⟩, ⟨areaIndex (2,3,8),false,(616607/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[187, 1, 219],⟨areaIndex (2,3,8),false,(308303/500000)⟩⟩, .regular ⟨.polynomial 9,[251, 37, 1, 25, 209],⟨areaIndex (0,2,5),true,(82343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 220, 226, 232, 0, 2, 5],⟨areaIndex (0,5,7),true,(169711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 221, 227, 233, 17, 240, 5],⟨areaIndex (1,4,7),true,(242143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[10, 219, 222, 184, 4, 246, 1],⟨areaIndex (0,5,8),true,(137569/1000000)⟩⟩, .regular ⟨.polynomial 19,[249, 0, 224],⟨areaIndex (0,3,5),true,(323569/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(323569/1000000)⟩, ⟨areaIndex (0,5,8),true,(137569/1000000)⟩, ⟨areaIndex (1,4,7),true,(242143/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(169711/1000000)⟩, ⟨areaIndex (0,2,5),true,(82343/500000)⟩, ⟨areaIndex (2,3,8),false,(308303/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(323569/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(155049/500000)⟩, ⟨areaIndex (1,2,3),true,(151959/500000)⟩, ⟨areaIndex (1,2,7),true,(58959/500000)⟩,
   ⟨areaIndex (1,2,8),true,(170357/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(242143/1000000)⟩, ⟨areaIndex (1,4,8),false,(574621/1000000)⟩, ⟨areaIndex (1,8,9),true,(64489/200000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(61877/500000)⟩, ⟨areaIndex (2,4,8),true,(63257/500000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),false,(151991/500000)⟩, ⟨areaIndex (3,4,7),true,(285767/1000000)⟩, ⟨areaIndex (3,4,8),true,(99767/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmStage0
