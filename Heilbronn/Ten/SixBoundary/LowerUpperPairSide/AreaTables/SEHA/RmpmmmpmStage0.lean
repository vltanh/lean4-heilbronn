module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(169177/250000)), ((21139/200000),(201211/500000)), ((45589/100000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((23469/62500),(881851/1000000)), ((10603/62500),(683183/1000000)), ((21133/200000),(645551/1000000)), ((264237/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,7),false,(73741729787/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,3),false,(96172820903/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (73741729787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (96172820903/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 8 1 2 3 5

def clause4 : Clause := [(relation4.index facts false).getD []]

def terms5 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation7 : Relation := .fan (0,5,7) 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .fan (1,2,3) 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .fan (1,4,7) 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .fan (1,4,9) 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,5,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 1 3 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (1,5,7) 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .fan (0,3,5) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   clause5_holds S hs,
   clause6_holds S hs,
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[51, 35, 49, 38, 11],⟨areaIndex (1,2,5),true,(53491/500000)⟩⟩, .regular ⟨.polynomial 1,[51, 17, 45, 34, 9],⟨areaIndex (1,3,8),true,(93663/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 29, 36, 30, 9],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 3,[31, 16, 26, 0, 4],⟨areaIndex (3,5,8),true,(21899/200000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 44, 32, 51, 3, 48, 8],⟨areaIndex (0,2,8),true,(20287/200000)⟩⟩, .regular ⟨.polynomial 5,[43],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 6,[27],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[17, 26, 49, 51, 58, 45, 44],⟨areaIndex (1,2,8),true,(16843/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[18, 27, 50, 52, 56, 42, 40],⟨areaIndex (1,7,8),true,(7117/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[19, 28, 51, 53, 55, 42, 39],⟨areaIndex (1,8,9),true,(16843/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[18, 27, 49, 55, 61, 48, 46],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[18, 38, 45, 0, 58, 6, 55],⟨areaIndex (0,7,8),true,(9413/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(9413/100000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (1,8,9),true,(16843/125000)⟩,
   ⟨areaIndex (1,7,8),true,(7117/62500)⟩, ⟨areaIndex (1,2,8),true,(16843/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(20287/200000)⟩, ⟨areaIndex (3,5,8),true,(21899/200000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,3,8),true,(93663/1000000)⟩, ⟨areaIndex (1,2,5),true,(53491/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[19, 39, 46, 1, 18, 17],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[20, 40, 47, 2, 7, 6],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 29, 5, 45, 63, 57, 55],⟨areaIndex (0,5,8),true,(57901/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, false⟩,[17, 29, 5, 46, 18, 15],⟨areaIndex (3,8,9),false,(15731/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 13, 40, 43, 67, 66, 65],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 13, 40, 43, 68, 67, 66],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 31, 40, 41, 47, 39, 38],⟨areaIndex (3,4,8),true,(120609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 32, 41, 42, 47, 16],⟨areaIndex (3,5,8),true,(1031/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[4, 32, 37, 38, 58, 12, 56],⟨areaIndex (1,2,7),true,(126659/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 9, 34],⟨areaIndex (0,5,7),true,(75733/250000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 56, 49],⟨areaIndex (1,2,3),true,(312659/1000000)⟩⟩, .regular ⟨.polynomial 9,[54, 14, 38],⟨areaIndex (1,4,7),true,(9371/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(9371/31250)⟩, ⟨areaIndex (1,2,3),true,(312659/1000000)⟩, ⟨areaIndex (0,5,7),true,(75733/250000)⟩,
   ⟨areaIndex (1,2,7),true,(126659/1000000)⟩, ⟨areaIndex (3,5,8),true,(1031/8000)⟩, ⟨areaIndex (3,4,8),true,(120609/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(11707/100000)⟩, ⟨areaIndex (3,8,9),false,(15731/25000)⟩,
   ⟨areaIndex (0,5,8),true,(57901/500000)⟩, ⟨areaIndex (2,5,7),false,(313263/500000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 10,[55, 14, 38],⟨areaIndex (1,4,9),true,(40093/125000)⟩⟩, .regular ⟨.polynomial 4,[2, 10, 53, 7, 19, 69, 29],⟨areaIndex (0,2,8),true,(16697/125000)⟩⟩,
   .regular ⟨.polynomial 5,[3],⟨areaIndex (1,2,5),true,(312659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[37, 8, 69, 71, 10, 61, 3],⟨areaIndex (1,7,8),true,(119717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[38, 9, 70, 72, 74, 61, 3],⟨areaIndex (1,8,9),true,(139429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[38, 9, 14, 73, 80, 6, 2],⟨areaIndex (1,2,8),true,(145111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[37, 57, 64, 9, 12, 4, 74],⟨areaIndex (0,7,8),true,(12439/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[38, 58, 65, 10, 4, 24],⟨areaIndex (2,5,7),false,(9719/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[19, 47, 4, 63, 81, 75, 10],⟨areaIndex (0,5,8),true,(7421/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, false⟩,[35, 47, 4, 64, 36, 33],⟨areaIndex (3,8,9),false,(157297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 47, 56, 57, 63, 55, 54],⟨areaIndex (3,4,8),true,(120809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 48, 57, 58, 63, 32],⟨areaIndex (3,5,8),true,(12981/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(12981/100000)⟩, ⟨areaIndex (3,4,8),true,(120809/1000000)⟩, ⟨areaIndex (3,8,9),false,(157297/250000)⟩,
   ⟨areaIndex (0,5,8),true,(7421/62500)⟩, ⟨areaIndex (2,5,7),false,(9719/15625)⟩, ⟨areaIndex (0,7,8),true,(12439/125000)⟩,
   ⟨areaIndex (1,2,8),true,(145111/1000000)⟩, ⟨areaIndex (1,8,9),true,(139429/1000000)⟩, ⟨areaIndex (1,7,8),true,(119717/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(312659/1000000)⟩, ⟨areaIndex (0,2,8),true,(16697/125000)⟩, ⟨areaIndex (1,4,9),true,(40093/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[2, 48, 53, 54, 13, 6, 72],⟨areaIndex (1,2,7),true,(13317/100000)⟩⟩, .regular ⟨.polynomial 7,[4, 6, 50],⟨areaIndex (0,5,7),true,(19453/62500)⟩⟩,
   .regular ⟨.polynomial 8,[1, 72, 65],⟨areaIndex (1,2,3),true,(31917/100000)⟩⟩, .regular ⟨.polynomial 10,[70, 10, 53],⟨areaIndex (1,4,9),true,(325429/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 4, 75, 63, 33],⟨areaIndex (1,5,8),true,(10689/100000)⟩⟩, .regular ⟨.polynomial 4,[2, 8, 69, 23, 14, 85, 45],⟨areaIndex (0,2,8),true,(27689/200000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 14, 55],⟨areaIndex (1,5,7),true,(319607/1000000)⟩⟩, .regular ⟨.polynomial 5,[4],⟨areaIndex (1,2,5),true,(31917/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[54, 9, 86, 88, 90, 77, 4],⟨areaIndex (1,8,9),true,(27991/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[54, 9, 12, 89, 96, 6, 1],⟨areaIndex (1,2,8),true,(14741/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[55, 10, 13, 90, 29, 80, 3],⟨areaIndex (1,7,8),true,(60247/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[54, 74, 81, 10, 29, 5, 91],⟨areaIndex (0,7,8),true,(20033/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(20033/200000)⟩, ⟨areaIndex (1,7,8),true,(60247/500000)⟩, ⟨areaIndex (1,2,8),true,(14741/100000)⟩,
   ⟨areaIndex (1,8,9),true,(27991/200000)⟩, ⟨areaIndex (1,2,5),true,(31917/100000)⟩, ⟨areaIndex (1,5,7),true,(319607/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(27689/200000)⟩, ⟨areaIndex (1,5,8),true,(10689/100000)⟩, ⟨areaIndex (1,4,9),true,(325429/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(31917/100000)⟩, ⟨areaIndex (0,5,7),true,(19453/62500)⟩, ⟨areaIndex (1,2,7),true,(13317/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[55, 75, 82, 11, 4, 41],⟨areaIndex (2,5,7),false,(621143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[36, 64, 2, 80, 98, 92, 11],⟨areaIndex (0,5,8),true,(29939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, false⟩,[52, 64, 5, 81, 53, 50],⟨areaIndex (3,8,9),false,(314591/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 64, 73, 74, 79, 48],⟨areaIndex (3,5,8),true,(16249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 64, 69, 70, 13, 6, 88],⟨areaIndex (1,2,7),true,(16809/125000)⟩⟩, .regular ⟨.polynomial 7,[3, 5, 66],⟨areaIndex (0,5,7),true,(312921/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 88, 81],⟨areaIndex (1,2,3),true,(40059/125000)⟩⟩, .regular ⟨.polynomial 13,[11, 80, 91, 83, 62],⟨areaIndex (2,5,9),true,(13577/100000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 4, 91, 79, 49],⟨areaIndex (1,5,8),true,(53943/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 7, 85, 39, 13, 101, 61],⟨areaIndex (0,2,8),true,(69771/500000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 2, 74, 14, 91, 81, 51],⟨areaIndex (1,8,9),true,(140807/1000000)⟩⟩, .regular ⟨.polynomial 12,[2, 12, 72],⟨areaIndex (1,5,7),true,(16069/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(16069/50000)⟩, ⟨areaIndex (1,8,9),true,(140807/1000000)⟩, ⟨areaIndex (0,2,8),true,(69771/500000)⟩,
   ⟨areaIndex (1,5,8),true,(53943/500000)⟩, ⟨areaIndex (2,5,9),true,(13577/100000)⟩, ⟨areaIndex (1,2,3),true,(40059/125000)⟩,
   ⟨areaIndex (0,5,7),true,(312921/1000000)⟩, ⟨areaIndex (1,2,7),true,(16809/125000)⟩, ⟨areaIndex (3,5,8),true,(16249/125000)⟩,
   ⟨areaIndex (3,8,9),false,(314591/500000)⟩, ⟨areaIndex (0,5,8),true,(29939/250000)⟩, ⟨areaIndex (2,5,7),false,(621143/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[5],⟨areaIndex (1,2,5),true,(40059/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[70, 9, 11, 105, 112, 6, 0],⟨areaIndex (1,2,8),true,(73993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[71, 10, 12, 106, 45, 96, 2],⟨areaIndex (1,7,8),true,(60343/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[70, 90, 97, 10, 45, 5, 107],⟨areaIndex (0,7,8),true,(12539/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[71, 91, 98, 11, 3, 57],⟨areaIndex (2,5,7),false,(620969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[52, 80, 2, 96, 114, 108, 11],⟨areaIndex (0,5,8),true,(119961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, false⟩,[68, 80, 7, 97, 69, 66],⟨areaIndex (3,8,9),false,(157293/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 80, 89, 90, 95, 64],⟨areaIndex (3,5,8),true,(130029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 80, 85, 86, 13, 6, 104],⟨areaIndex (1,2,7),true,(134751/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 5, 82],⟨areaIndex (0,5,7),true,(313273/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 104, 97],⟨areaIndex (1,2,3),true,(320751/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 96, 107, 99, 78],⟨areaIndex (2,5,9),true,(27189/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(27189/200000)⟩, ⟨areaIndex (1,2,3),true,(320751/1000000)⟩, ⟨areaIndex (0,5,7),true,(313273/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(134751/1000000)⟩, ⟨areaIndex (3,5,8),true,(130029/1000000)⟩, ⟨areaIndex (3,8,9),false,(157293/250000)⟩,
   ⟨areaIndex (0,5,8),true,(119961/1000000)⟩, ⟨areaIndex (2,5,7),false,(620969/1000000)⟩, ⟨areaIndex (0,7,8),true,(12539/125000)⟩,
   ⟨areaIndex (1,7,8),true,(60343/500000)⟩, ⟨areaIndex (1,2,8),true,(73993/500000)⟩, ⟨areaIndex (1,2,5),true,(40059/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[11, 4, 107, 95, 65],⟨areaIndex (1,5,8),true,(54043/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 7, 101, 55, 12, 117, 77],⟨areaIndex (0,2,8),true,(27953/200000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 2, 90, 13, 107, 97, 67],⟨areaIndex (1,8,9),true,(5649/40000)⟩⟩, .regular ⟨.polynomial 12,[2, 12, 88],⟨areaIndex (1,5,7),true,(80443/250000)⟩⟩,
   .regular ⟨.polynomial 5,[5],⟨areaIndex (1,2,5),true,(320751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[86, 9, 11, 121, 128, 6, 0],⟨areaIndex (1,2,8),true,(148107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[87, 10, 12, 122, 61, 112, 2],⟨areaIndex (1,7,8),true,(120729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[86, 106, 113, 10, 61, 5, 123],⟨areaIndex (0,7,8),true,(100341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[87, 107, 114, 11, 3, 73],⟨areaIndex (2,5,7),false,(155233/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[68, 96, 2, 112, 130, 124, 11],⟨areaIndex (0,5,8),true,(30001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, false⟩,[84, 96, 7, 113, 85, 82],⟨areaIndex (3,8,9),false,(39323/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 96, 105, 106, 111, 80],⟨areaIndex (3,5,8),true,(32509/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(32509/250000)⟩, ⟨areaIndex (3,8,9),false,(39323/62500)⟩, ⟨areaIndex (0,5,8),true,(30001/250000)⟩,
   ⟨areaIndex (2,5,7),false,(155233/250000)⟩, ⟨areaIndex (0,7,8),true,(100341/1000000)⟩, ⟨areaIndex (1,7,8),true,(120729/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(148107/1000000)⟩, ⟨areaIndex (1,2,5),true,(320751/1000000)⟩, ⟨areaIndex (1,5,7),true,(80443/250000)⟩,
   ⟨areaIndex (1,8,9),true,(5649/40000)⟩, ⟨areaIndex (0,2,8),true,(27953/200000)⟩, ⟨areaIndex (1,5,8),true,(54043/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 96, 101, 102, 13, 6, 120],⟨areaIndex (1,2,7),true,(13481/100000)⟩⟩, .regular ⟨.polynomial 7,[3, 5, 98],⟨areaIndex (0,5,7),true,(62669/200000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 120, 113],⟨areaIndex (1,2,3),true,(32081/100000)⟩⟩, .regular ⟨.polynomial 13,[10, 112, 123, 115, 94],⟨areaIndex (2,5,9),true,(67991/500000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 4, 123, 111, 81],⟨areaIndex (1,5,8),true,(3379/31250)⟩⟩, .regular ⟨.polynomial 4,[2, 7, 117, 71, 12, 133, 93],⟨areaIndex (0,2,8),true,(34953/250000)⟩⟩,
   .regular ⟨.polynomial 14,[88, 2, 106, 13, 123, 113, 83],⟨areaIndex (1,8,9),true,(28263/200000)⟩⟩, .regular ⟨.polynomial 12,[2, 12, 104],⟨areaIndex (1,5,7),true,(321857/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[5],⟨areaIndex (1,2,5),true,(32081/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[102, 9, 11, 137, 144, 6, 0],⟨areaIndex (1,2,8),true,(37033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[103, 10, 12, 138, 77, 128, 2],⟨areaIndex (1,7,8),true,(60369/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[102, 122, 129, 10, 77, 5, 139],⟨areaIndex (0,7,8),true,(25087/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(25087/250000)⟩, ⟨areaIndex (1,7,8),true,(60369/500000)⟩, ⟨areaIndex (1,2,8),true,(37033/250000)⟩,
   ⟨areaIndex (1,2,5),true,(32081/100000)⟩, ⟨areaIndex (1,5,7),true,(321857/1000000)⟩, ⟨areaIndex (1,8,9),true,(28263/200000)⟩,
   ⟨areaIndex (0,2,8),true,(34953/250000)⟩, ⟨areaIndex (1,5,8),true,(3379/31250)⟩, ⟨areaIndex (2,5,9),true,(67991/500000)⟩,
   ⟨areaIndex (1,2,3),true,(32081/100000)⟩, ⟨areaIndex (0,5,7),true,(62669/200000)⟩, ⟨areaIndex (1,2,7),true,(13481/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[103, 123, 130, 11, 3, 89],⟨areaIndex (2,5,7),false,(155231/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[84, 112, 2, 128, 146, 140, 11],⟨areaIndex (0,5,8),true,(120013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, false⟩,[100, 112, 7, 129, 101, 98],⟨areaIndex (3,8,9),false,(629167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[92, 15, 122, 125, 6, 134],⟨areaIndex (1,5,8),true,(108137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 113, 122, 123, 128, 97],⟨areaIndex (3,5,8),true,(65019/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[2, 113, 118, 119, 14, 7, 137],⟨areaIndex (1,2,7),true,(67411/500000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 6, 115],⟨areaIndex (0,5,7),true,(313361/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 137, 130],⟨areaIndex (1,2,3),true,(160411/500000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 9, 117],⟨areaIndex (1,5,7),true,(103/320)⟩⟩, .regular ⟨.polynomial 13,[12, 130, 141, 133, 112],⟨areaIndex (2,5,9),true,(13599/100000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 8, 134, 88, 13, 150, 110],⟨areaIndex (0,2,8),true,(69911/500000)⟩⟩, .regular ⟨.polynomial 14,[105, 1, 123, 14, 140, 130, 100],⟨areaIndex (1,8,9),true,(70667/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(70667/500000)⟩, ⟨areaIndex (0,2,8),true,(69911/500000)⟩, ⟨areaIndex (2,5,9),true,(13599/100000)⟩,
   ⟨areaIndex (1,5,7),true,(103/320)⟩, ⟨areaIndex (1,2,3),true,(160411/500000)⟩, ⟨areaIndex (0,5,7),true,(313361/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(67411/500000)⟩, ⟨areaIndex (3,5,8),true,(65019/500000)⟩, ⟨areaIndex (1,5,8),true,(108137/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(629167/1000000)⟩, ⟨areaIndex (0,5,8),true,(120013/1000000)⟩, ⟨areaIndex (2,5,7),false,(155231/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 5,[4],⟨areaIndex (1,2,5),true,(160411/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[118, 8, 11, 153, 160, 5, 0],⟨areaIndex (1,2,8),true,(74069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[119, 9, 12, 154, 93, 144, 5],⟨areaIndex (1,7,8),true,(6037/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[118, 138, 145, 9, 93, 4, 155],⟨areaIndex (0,7,8),true,(100349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[99, 127, 1, 143, 161, 155, 9],⟨areaIndex (0,5,8),true,(24003/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, false⟩,[115, 127, 5, 144, 116, 113],⟨areaIndex (3,8,9),false,(314583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[0, 126, 131, 132, 10, 4, 150],⟨areaIndex (1,2,7),true,(5393/40000)⟩⟩, .regular ⟨.polynomial 16,[159, 2, 14],⟨areaIndex (0,3,5),true,(343053/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 4, 129],⟨areaIndex (0,5,7),true,(78341/250000)⟩⟩, .regular ⟨.polynomial 8,[2, 151, 144],⟨areaIndex (1,2,3),true,(12833/40000)⟩⟩,
   .regular ⟨.polynomial 9,[149, 7, 133],⟨areaIndex (1,4,7),true,(15337/50000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (1,2,5),true,(12833/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(12833/40000)⟩, ⟨areaIndex (1,4,7),true,(15337/50000)⟩, ⟨areaIndex (1,2,3),true,(12833/40000)⟩,
   ⟨areaIndex (0,5,7),true,(78341/250000)⟩, ⟨areaIndex (0,3,5),true,(343053/1000000)⟩, ⟨areaIndex (1,2,7),true,(5393/40000)⟩,
   ⟨areaIndex (3,8,9),false,(314583/500000)⟩, ⟨areaIndex (0,5,8),true,(24003/200000)⟩, ⟨areaIndex (0,7,8),true,(100349/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(6037/50000)⟩, ⟨areaIndex (1,2,8),true,(74069/500000)⟩, ⟨areaIndex (1,2,5),true,(160411/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[129, 19, 7, 164, 171, 2, 0],⟨areaIndex (1,2,8),true,(148139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[7, 133, 138, 139, 3, 0, 157],⟨areaIndex (1,2,7),true,(67413/500000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 156, 149],⟨areaIndex (1,2,3),true,(160413/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(160413/500000)⟩, ⟨areaIndex (1,2,7),true,(67413/500000)⟩, ⟨areaIndex (1,2,8),true,(148139/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(343053/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(78341/250000)⟩, ⟨areaIndex (0,5,8),true,(24003/200000)⟩, ⟨areaIndex (0,7,8),true,(100349/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(160413/500000)⟩, ⟨areaIndex (1,2,7),true,(67413/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(15337/50000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmStage0
