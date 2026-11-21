module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((421369/1000000),(907/1000)), ((119863/1000000),(793217/1000000)), ((21133/200000),(645551/1000000)), ((10339/31250),(907/1000)), ((71/100),(1)), ((119863/1000000),(288731/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(421329362903/500000000000)⟩, ⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,4,9),false,(82470339981/125000000000)⟩,
   ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52297248381/125000000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(61562673177/500000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(53040259221/125000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(41800444489/125000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (421329362903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72702751619/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (82470339981/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52297248381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (61562673177/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (53040259221/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (41800444489/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (4,5,9) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 1 3 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 7 0 4 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,1,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (3,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,5,7,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,1,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,2,3) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,4,9) 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .fan (3,5,9) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (4,8,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨4,3,5,8,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 7 0 4 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 7 1 2 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 9 0 2 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 9 1 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,5,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (4,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,8,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 1 7 0 4 5 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 3 0 4 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 3 5 1 2 4 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,3,4,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,3,4) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 3 0 4 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,0,1,5,7⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 8 2 4 5 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 17, 13],⟨areaIndex (4,8,9),false,(656659/1000000)⟩⟩, .regular ⟨.polynomial 0,[1, 18, 15],⟨areaIndex (5,8,9),false,(470659/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[48, 18, 45, 27, 10],⟨areaIndex (2,4,5),true,(352123/1000000)⟩⟩, .regular ⟨.polynomial 2,[51, 19, 46, 34, 8],⟨areaIndex (0,5,9),true,(56089/500000)⟩⟩,
   .regular ⟨.polynomial 3,[26, 20, 25, 21, 5],⟨areaIndex (5,8,9),true,(7779/50000)⟩⟩, .regular ⟨.polynomial 4,[27, 19, 24, 22, 3],⟨areaIndex (3,4,8),true,(55129/500000)⟩⟩,
   .regular ⟨.polynomial 5,[22, 18, 21, 1, 5],⟨areaIndex (5,7,9),true,(60161/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 40, 25, 46, 33, 41, 13],⟨areaIndex (2,5,7),true,(3043/25000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 34, 41, 54, 52, 46, 11],⟨areaIndex (0,1,7),true,(96911/1000000)⟩⟩, .regular ⟨.polynomial 8,[52, 29, 25, 53, 5, 33, 17],⟨areaIndex (3,5,7),true,(22933/200000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 54, 43],⟨areaIndex (0,1,3),true,(282911/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 33, 28],⟨areaIndex (3,4,5),true,(148129/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(148129/500000)⟩, ⟨areaIndex (0,1,3),true,(282911/1000000)⟩, ⟨areaIndex (3,5,7),true,(22933/200000)⟩,
   ⟨areaIndex (0,1,7),true,(96911/1000000)⟩, ⟨areaIndex (2,5,7),true,(3043/25000)⟩, ⟨areaIndex (5,7,9),true,(60161/500000)⟩,
   ⟨areaIndex (3,4,8),true,(55129/500000)⟩, ⟨areaIndex (5,8,9),true,(7779/50000)⟩, ⟨areaIndex (0,5,9),true,(56089/500000)⟩,
   ⟨areaIndex (2,4,5),true,(352123/1000000)⟩, ⟨areaIndex (5,8,9),false,(470659/1000000)⟩, ⟨areaIndex (4,8,9),false,(656659/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[2, 32, 5],⟨areaIndex (3,5,9),true,(327987/1000000)⟩⟩, .regular ⟨.polynomial 12,[56],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,3,5),false,(351871/500000)⟩⟩, .regular ⟨.polynomial 14,[45],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[26, 36, 56, 60, 59, 4, 32],⟨areaIndex (4,5,7),true,(330071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[27, 37, 57, 61, 59, 11, 31],⟨areaIndex (4,7,8),true,(58507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[28, 38, 58, 62, 59, 40, 13],⟨areaIndex (5,7,8),true,(100393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[25, 43, 51, 52, 54, 46, 44],⟨areaIndex (2,7,9),true,(2289/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[5, 10, 12, 48, 70, 9, 68],⟨areaIndex (0,1,7),true,(125847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[22, 38, 43, 15, 68, 67, 7],⟨areaIndex (0,2,8),true,(143929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[23, 39, 44, 16, 45, 22],⟨areaIndex (4,8,9),false,(55831/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[24, 40, 45, 17, 10, 39],⟨areaIndex (5,8,9),true,(163413/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(163413/1000000)⟩, ⟨areaIndex (4,8,9),false,(55831/100000)⟩, ⟨areaIndex (0,2,8),true,(143929/500000)⟩,
   ⟨areaIndex (0,1,7),true,(125847/1000000)⟩, ⟨areaIndex (2,7,9),true,(2289/20000)⟩, ⟨areaIndex (5,7,8),true,(100393/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(58507/500000)⟩, ⟨areaIndex (4,5,7),true,(330071/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(351871/500000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(327987/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[1, 36, 39, 6, 70, 2, 69],⟨areaIndex (0,2,7),true,(165669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[2, 37, 40, 7, 41, 1],⟨areaIndex (5,7,9),true,(71411/500000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 38],⟨areaIndex (4,5,9),true,(700243/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 71, 60],⟨areaIndex (0,1,3),true,(311847/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 72, 56],⟨areaIndex (0,2,3),true,(351669/1000000)⟩⟩, .regular ⟨.polynomial 18,[55, 9, 44],⟨areaIndex (2,4,9),true,(6009/20000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 50, 4],⟨areaIndex (3,5,9),true,(350487/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 46, 43],⟨areaIndex (4,8,9),true,(151507/500000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 2, 77, 29, 43],⟨areaIndex (2,5,9),true,(16529/125000)⟩⟩, .regular ⟨.polynomial 1,[79, 6, 76, 3, 41],⟨areaIndex (2,4,5),true,(72259/200000)⟩⟩,
   .regular ⟨.polynomial 22,[80, 2, 76, 4, 42],⟨areaIndex (2,4,8),true,(47/320)⟩⟩, .regular ⟨.polynomial 23,[23, 3, 58, 52, 35],⟨areaIndex (3,4,8),true,(29199/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(29199/250000)⟩, ⟨areaIndex (2,4,8),true,(47/320)⟩, ⟨areaIndex (2,4,5),true,(72259/200000)⟩,
   ⟨areaIndex (2,5,9),true,(16529/125000)⟩, ⟨areaIndex (4,8,9),true,(151507/500000)⟩, ⟨areaIndex (3,5,9),true,(350487/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(6009/20000)⟩, ⟨areaIndex (0,2,3),true,(351669/1000000)⟩, ⟨areaIndex (0,1,3),true,(311847/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(700243/1000000)⟩, ⟨areaIndex (5,7,9),true,(71411/500000)⟩, ⟨areaIndex (0,2,7),true,(165669/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[22, 24, 79, 65, 20],⟨areaIndex (0,3,5),true,(276537/1000000)⟩⟩, .regular ⟨.polynomial 25,[23, 10, 80, 4, 21],⟨areaIndex (0,5,9),true,(40267/125000)⟩⟩,
   .regular ⟨.polynomial 26,[67, 55, 4, 60, 39],⟨areaIndex (2,5,8),true,(124667/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 12, 8, 56, 40],⟨areaIndex (5,8,9),true,(168009/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[85, 13, 2, 10, 48],⟨areaIndex (2,5,9),true,(91979/500000)⟩⟩, .regular ⟨.polynomial 5,[14, 53, 56, 1, 18],⟨areaIndex (5,7,9),true,(36157/250000)⟩⟩,
   .regular ⟨.polynomial 28,[85, 22, 15, 17, 4, 68, 50],⟨areaIndex (2,5,7),true,(101063/500000)⟩⟩, .regular ⟨.polynomial 8,[86, 63, 16, 87, 5, 67, 51],⟨areaIndex (3,5,7),true,(13751/100000)⟩⟩,
   .regular ⟨.polynomial 29,[83, 27, 78, 70, 81, 68, 29],⟨areaIndex (1,4,7),true,(111983/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 3, 8, 25, 31, 65, 30],⟨areaIndex (0,7,9),true,(30823/200000)⟩⟩,
   .regular ⟨.polynomial 31,[85, 4, 80, 26, 83, 66, 31],⟨areaIndex (1,7,9),true,(10041/100000)⟩⟩, .regular ⟨.polynomial 32,[75, 4, 3],⟨areaIndex (2,3,5),true,(108159/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(108159/250000)⟩, ⟨areaIndex (1,7,9),true,(10041/100000)⟩, ⟨areaIndex (0,7,9),true,(30823/200000)⟩,
   ⟨areaIndex (1,4,7),true,(111983/1000000)⟩, ⟨areaIndex (3,5,7),true,(13751/100000)⟩, ⟨areaIndex (2,5,7),true,(101063/500000)⟩,
   ⟨areaIndex (5,7,9),true,(36157/250000)⟩, ⟨areaIndex (2,5,9),true,(91979/500000)⟩, ⟨areaIndex (5,8,9),true,(168009/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(124667/1000000)⟩, ⟨areaIndex (0,5,9),true,(40267/125000)⟩, ⟨areaIndex (0,3,5),true,(276537/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[13, 9, 65],⟨areaIndex (2,4,5),true,(182271/500000)⟩⟩, .regular ⟨.polynomial 10,[13, 71, 66],⟨areaIndex (3,4,5),true,(75699/250000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 70, 8],⟨areaIndex (3,5,9),true,(187569/500000)⟩⟩, .regular ⟨.polynomial 34,[68, 51, 19],⟨areaIndex (5,8,9),false,(89329/200000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,3,5),false,(174301/250000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (3,4,5),false,(141841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[64, 74, 8, 98, 96, 18, 22],⟨areaIndex (4,7,8),true,(15309/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[65, 75, 9, 99, 96, 77, 15],⟨areaIndex (5,7,8),true,(50931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[65, 73, 97, 98, 100, 80, 12],⟨areaIndex (3,7,8),true,(49167/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[63, 81, 12, 90, 92, 84, 27],⟨areaIndex (2,7,9),true,(29231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[5, 14, 15, 86, 108, 30, 106],⟨areaIndex (0,1,7),true,(31289/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[6, 15, 16, 87, 89, 9],⟨areaIndex (3,4,7),true,(95417/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(95417/1000000)⟩, ⟨areaIndex (0,1,7),true,(31289/200000)⟩, ⟨areaIndex (2,7,9),true,(29231/250000)⟩,
   ⟨areaIndex (3,7,8),true,(49167/500000)⟩, ⟨areaIndex (5,7,8),true,(50931/500000)⟩, ⟨areaIndex (4,7,8),true,(15309/125000)⟩,
   ⟨areaIndex (3,4,5),false,(141841/250000)⟩, ⟨areaIndex (2,3,5),false,(174301/250000)⟩, ⟨areaIndex (5,8,9),false,(89329/200000)⟩,
   ⟨areaIndex (3,5,9),true,(187569/500000)⟩, ⟨areaIndex (3,4,5),true,(75699/250000)⟩, ⟨areaIndex (2,4,5),true,(182271/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[7, 16, 17, 88, 44, 6],⟨areaIndex (4,5,7),false,(290143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[63, 76, 3, 87, 47, 104, 23],⟨areaIndex (0,5,7),true,(7127/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[8, 79, 84, 26, 33, 108, 48],⟨areaIndex (0,2,8),true,(299993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[9, 80, 85, 27, 15, 14],⟨areaIndex (2,5,8),true,(13067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[10, 81, 86, 28, 87, 64],⟨areaIndex (4,8,9),false,(110233/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[11, 82, 87, 29, 14, 38],⟨areaIndex (5,8,9),true,(11017/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 10, 11, 83, 109, 4],⟨areaIndex (0,5,8),true,(94663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[67, 1, 35, 84, 17, 90],⟨areaIndex (3,4,8),true,(119147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[3, 80, 83, 13, 114, 5, 113],⟨areaIndex (0,2,7),true,(168659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[4, 81, 84, 14, 42, 3],⟨areaIndex (5,7,9),true,(147897/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 82],⟨areaIndex (4,5,9),true,(43857/62500)⟩⟩, .regular ⟨.polynomial 16,[12, 115, 104],⟨areaIndex (0,1,3),true,(68489/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(68489/200000)⟩, ⟨areaIndex (4,5,9),true,(43857/62500)⟩, ⟨areaIndex (5,7,9),true,(147897/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(168659/1000000)⟩, ⟨areaIndex (3,4,8),true,(119147/1000000)⟩, ⟨areaIndex (0,5,8),true,(94663/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(11017/62500)⟩, ⟨areaIndex (4,8,9),false,(110233/200000)⟩, ⟨areaIndex (2,5,8),true,(13067/100000)⟩,
   ⟨areaIndex (0,2,8),true,(299993/1000000)⟩, ⟨areaIndex (0,5,7),true,(7127/25000)⟩, ⟨areaIndex (4,5,7),false,(290143/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[3, 116, 100],⟨areaIndex (0,2,3),true,(354659/1000000)⟩⟩, .regular ⟨.polynomial 35,[115, 6, 90],⟨areaIndex (0,4,5),true,(280663/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[102, 100, 14],⟨areaIndex (2,3,4),true,(281417/1000000)⟩⟩, .regular ⟨.polynomial 37,[40, 11, 92],⟨areaIndex (2,4,5),true,(74109/200000)⟩⟩,
   .regular ⟨.polynomial 18,[102, 18, 91],⟨areaIndex (2,4,9),true,(75731/250000)⟩⟩, .regular ⟨.polynomial 38,[9, 99, 94],⟨areaIndex (3,4,5),true,(305147/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 98, 8],⟨areaIndex (3,5,9),true,(378407/1000000)⟩⟩, .regular ⟨.polynomial 39,[22, 99, 91],⟨areaIndex (3,8,9),true,(142167/500000)⟩⟩,
   .regular ⟨.polynomial 20,[25, 95, 92],⟨areaIndex (4,8,9),true,(38559/125000)⟩⟩, .regular ⟨.polynomial 40,[6, 37, 109, 3, 28],⟨areaIndex (3,4,7),true,(96207/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[128, 1, 124, 5, 90],⟨areaIndex (2,4,8),true,(14921/100000)⟩⟩, .regular ⟨.polynomial 24,[69, 5, 9, 35, 67],⟨areaIndex (0,3,5),true,(71623/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(71623/250000)⟩, ⟨areaIndex (2,4,8),true,(14921/100000)⟩, ⟨areaIndex (3,4,7),true,(96207/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(38559/125000)⟩, ⟨areaIndex (3,8,9),true,(142167/500000)⟩, ⟨areaIndex (3,5,9),true,(378407/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(305147/1000000)⟩, ⟨areaIndex (2,4,9),true,(75731/250000)⟩, ⟨areaIndex (2,4,5),true,(74109/200000)⟩,
   ⟨areaIndex (2,3,4),true,(281417/1000000)⟩, ⟨areaIndex (0,4,5),true,(280663/1000000)⟩, ⟨areaIndex (0,2,3),true,(354659/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[70, 13, 10, 43, 68],⟨areaIndex (0,5,9),true,(68629/200000)⟩⟩, .regular ⟨.polynomial 41,[11, 19, 0, 102, 85],⟨areaIndex (0,5,8),true,(96581/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 103, 10, 108, 32],⟨areaIndex (2,5,8),true,(65827/500000)⟩⟩, .regular ⟨.polynomial 3,[109, 16, 8, 104, 33],⟨areaIndex (5,8,9),true,(22131/125000)⟩⟩,
   .regular ⟨.polynomial 4,[110, 7, 8, 105, 36],⟨areaIndex (3,4,8),true,(123433/1000000)⟩⟩, .regular ⟨.polynomial 27,[134, 18, 4, 12, 97],⟨areaIndex (2,5,9),true,(192249/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[19, 102, 105, 2, 25],⟨areaIndex (5,7,9),true,(37069/250000)⟩⟩, .regular ⟨.polynomial 42,[17, 44, 20, 32, 6, 46, 99],⟨areaIndex (1,5,7),true,(25051/125000)⟩⟩,
   .regular ⟨.polynomial 43,[100, 39, 18, 119, 7, 17, 21],⟨areaIndex (0,2,3),false,(69967/100000)⟩⟩, .regular ⟨.polynomial 28,[19, 35, 22, 24, 8, 119, 101],⟨areaIndex (2,5,7),true,(208011/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[132, 50, 120, 128, 130, 16, 41],⟨areaIndex (1,4,7),true,(57823/500000)⟩⟩, .regular ⟨.polynomial 8,[21, 115, 24, 139, 10, 13, 103],⟨areaIndex (3,5,7),true,(141311/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(141311/1000000)⟩, ⟨areaIndex (1,4,7),true,(57823/500000)⟩, ⟨areaIndex (2,5,7),true,(208011/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(69967/100000)⟩, ⟨areaIndex (1,5,7),true,(25051/125000)⟩, ⟨areaIndex (5,7,9),true,(37069/250000)⟩,
   ⟨areaIndex (2,5,9),true,(192249/1000000)⟩, ⟨areaIndex (3,4,8),true,(123433/1000000)⟩, ⟨areaIndex (5,8,9),true,(22131/125000)⟩,
   ⟨areaIndex (2,5,8),true,(65827/500000)⟩, ⟨areaIndex (0,5,8),true,(96581/1000000)⟩, ⟨areaIndex (0,5,9),true,(68629/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[23, 5, 12, 38, 82, 116, 43],⟨areaIndex (0,7,9),true,(160687/1000000)⟩⟩, .regular ⟨.polynomial 31,[136, 6, 131, 39, 134, 117, 44],⟨areaIndex (1,7,9),true,(6459/62500)⟩⟩,
   .regular ⟨.polynomial 45,[140, 12, 115],⟨areaIndex (0,4,5),true,(282581/1000000)⟩⟩, .regular ⟨.polynomial 46,[132, 7, 3],⟨areaIndex (1,3,5),true,(434719/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[128, 126, 18],⟨areaIndex (2,3,4),true,(282207/1000000)⟩⟩, .regular ⟨.polynomial 32,[129, 7, 5],⟨areaIndex (2,3,5),true,(221161/500000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 15, 119],⟨areaIndex (2,4,5),true,(46733/125000)⟩⟩, .regular ⟨.polynomial 10,[14, 125, 120],⟨areaIndex (3,4,5),true,(309433/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 124, 13],⟨areaIndex (3,5,9),true,(382587/1000000)⟩⟩, .regular ⟨.polynomial 34,[122, 105, 24],⟨areaIndex (5,8,9),false,(441187/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7],⟨areaIndex (0,2,5),true,(282581/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,5),false,(690567/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(690567/1000000)⟩, ⟨areaIndex (0,2,5),true,(282581/1000000)⟩, ⟨areaIndex (5,8,9),false,(441187/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(382587/1000000)⟩, ⟨areaIndex (3,4,5),true,(309433/1000000)⟩, ⟨areaIndex (2,4,5),true,(46733/125000)⟩,
   ⟨areaIndex (2,3,5),true,(221161/500000)⟩, ⟨areaIndex (2,3,4),true,(282207/1000000)⟩, ⟨areaIndex (1,3,5),true,(434719/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(282581/1000000)⟩, ⟨areaIndex (1,7,9),true,(6459/62500)⟩, ⟨areaIndex (0,7,9),true,(160687/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 13,[6],⟨areaIndex (3,4,5),false,(278839/500000)⟩⟩, .regular ⟨.polynomial 14,[8],⟨areaIndex (2,4,5),false,(717793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[120, 130, 13, 154, 152, 21, 29],⟨areaIndex (4,7,8),true,(12467/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[121, 131, 14, 155, 25, 133, 23],⟨areaIndex (5,7,8),true,(103353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[121, 129, 26, 154, 156, 30, 16],⟨areaIndex (3,7,8),true,(99189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[119, 31, 18, 146, 148, 140, 36],⟨areaIndex (2,7,9),true,(117209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 18, 20, 142, 164, 42, 162],⟨areaIndex (0,1,7),true,(168137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[7, 19, 21, 143, 7],⟨areaIndex (2,5,7),false,(7129/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[8, 20, 22, 144, 15, 12],⟨areaIndex (3,4,7),true,(4971/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[8, 134, 139, 28, 44, 163, 10],⟨areaIndex (0,2,8),true,(303243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[9, 135, 140, 29, 16, 15],⟨areaIndex (2,5,8),true,(136109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[10, 136, 141, 30, 142, 119],⟨areaIndex (4,8,9),false,(273051/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(273051/500000)⟩, ⟨areaIndex (2,5,8),true,(136109/1000000)⟩, ⟨areaIndex (0,2,8),true,(303243/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(4971/50000)⟩, ⟨areaIndex (2,5,7),false,(7129/15625)⟩, ⟨areaIndex (0,1,7),true,(168137/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(117209/1000000)⟩, ⟨areaIndex (3,7,8),true,(99189/1000000)⟩, ⟨areaIndex (5,7,8),true,(103353/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(12467/100000)⟩, ⟨areaIndex (2,4,5),false,(717793/1000000)⟩, ⟨areaIndex (3,4,5),false,(278839/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[11, 137, 142, 31, 15, 49],⟨areaIndex (5,8,9),true,(9041/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[121, 0, 40, 138, 22, 36],⟨areaIndex (0,5,8),true,(24627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[122, 1, 41, 139, 18, 145],⟨areaIndex (3,4,8),true,(61769/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[3, 135, 138, 12, 169, 5, 168],⟨areaIndex (0,2,7),true,(84957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[4, 136, 139, 13, 53, 3],⟨areaIndex (5,7,9),true,(150293/1000000)⟩⟩, .regular ⟨.polynomial 15,[13, 137],⟨areaIndex (4,5,9),true,(703203/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 170, 159],⟨areaIndex (0,1,3),true,(354137/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 171, 155],⟨areaIndex (0,2,3),true,(177957/500000)⟩⟩,
   .regular ⟨.polynomial 35,[170, 6, 145],⟨areaIndex (0,4,5),true,(71127/250000)⟩⟩, .regular ⟨.polynomial 48,[162, 34, 12],⟨areaIndex (1,3,4),true,(154033/500000)⟩⟩,
   .regular ⟨.polynomial 36,[158, 156, 13],⟨areaIndex (2,3,4),true,(14271/50000)⟩⟩, .regular ⟨.polynomial 37,[48, 12, 148],⟨areaIndex (2,4,5),true,(378319/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(378319/1000000)⟩, ⟨areaIndex (2,3,4),true,(14271/50000)⟩, ⟨areaIndex (1,3,4),true,(154033/500000)⟩,
   ⟨areaIndex (0,4,5),true,(71127/250000)⟩, ⟨areaIndex (0,2,3),true,(177957/500000)⟩, ⟨areaIndex (0,1,3),true,(354137/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(703203/1000000)⟩, ⟨areaIndex (5,7,9),true,(150293/1000000)⟩, ⟨areaIndex (0,2,7),true,(84957/500000)⟩,
   ⟨areaIndex (3,4,8),true,(61769/500000)⟩, ⟨areaIndex (0,5,8),true,(24627/250000)⟩, ⟨areaIndex (5,8,9),true,(9041/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[158, 18, 147],⟨areaIndex (2,4,9),true,(303209/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 155, 150],⟨areaIndex (3,4,5),true,(154769/500000)⟩⟩,
   .regular ⟨.polynomial 19,[38, 154, 9],⟨areaIndex (3,5,9),true,(96151/250000)⟩⟩, .regular ⟨.polynomial 39,[22, 155, 147],⟨areaIndex (3,8,9),true,(285189/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[25, 151, 148],⟨areaIndex (4,8,9),true,(31067/100000)⟩⟩, .regular ⟨.polynomial 49,[187, 35, 30, 176, 44],⟨areaIndex (1,2,5),true,(96353/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 164, 174, 6, 22],⟨areaIndex (1,2,4),true,(96753/1000000)⟩⟩, .regular ⟨.polynomial 51,[178, 4, 39, 166, 31],⟨areaIndex (1,3,9),true,(110339/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 44, 168, 6, 32],⟨areaIndex (3,4,7),true,(100091/1000000)⟩⟩, .regular ⟨.polynomial 22,[187, 4, 183, 8, 149],⟨areaIndex (2,4,8),true,(37519/250000)⟩⟩,
   .regular ⟨.polynomial 24,[35, 8, 13, 40, 32],⟨areaIndex (0,3,5),true,(297179/1000000)⟩⟩, .regular ⟨.polynomial 25,[36, 17, 14, 53, 33],⟨areaIndex (0,5,9),true,(353037/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(353037/1000000)⟩, ⟨areaIndex (0,3,5),true,(297179/1000000)⟩, ⟨areaIndex (2,4,8),true,(37519/250000)⟩,
   ⟨areaIndex (3,4,7),true,(100091/1000000)⟩, ⟨areaIndex (1,3,9),true,(110339/1000000)⟩, ⟨areaIndex (1,2,4),true,(96753/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(96353/1000000)⟩, ⟨areaIndex (4,8,9),true,(31067/100000)⟩, ⟨areaIndex (3,8,9),true,(285189/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(96151/250000)⟩, ⟨areaIndex (3,4,5),true,(154769/500000)⟩, ⟨areaIndex (2,4,9),true,(303209/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[15, 23, 0, 161, 144],⟨areaIndex (0,5,8),true,(100013/1000000)⟩⟩, .regular ⟨.polynomial 26,[43, 162, 13, 167, 36],⟨areaIndex (2,5,8),true,(34213/250000)⟩⟩,
   .regular ⟨.polynomial 3,[168, 20, 11, 163, 37],⟨areaIndex (5,8,9),true,(36281/200000)⟩⟩, .regular ⟨.polynomial 4,[169, 10, 11, 164, 41],⟨areaIndex (3,4,8),true,(31401/250000)⟩⟩,
   .regular ⟨.polynomial 27,[193, 22, 4, 15, 156],⟨areaIndex (2,5,9),true,(97963/500000)⟩⟩, .regular ⟨.polynomial 5,[23, 161, 164, 2, 29],⟨areaIndex (5,7,9),true,(75323/500000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 10, 24, 23, 6, 20, 158],⟨areaIndex (1,3,5),true,(221091/500000)⟩⟩, .regular ⟨.polynomial 42,[22, 53, 25, 36, 7, 56, 159],⟨areaIndex (1,5,7),true,(21413/100000)⟩⟩,
   .regular ⟨.polynomial 43,[160, 44, 23, 179, 8, 21, 26],⟨areaIndex (0,2,3),false,(683403/1000000)⟩⟩, .regular ⟨.polynomial 28,[24, 39, 27, 29, 9, 179, 161],⟨areaIndex (2,5,7),true,(52737/250000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 58, 180, 3, 190, 20, 46],⟨areaIndex (1,4,7),true,(60517/500000)⟩⟩, .regular ⟨.polynomial 8,[26, 175, 29, 199, 11, 14, 163],⟨areaIndex (3,5,7),true,(72257/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(72257/500000)⟩, ⟨areaIndex (1,4,7),true,(60517/500000)⟩, ⟨areaIndex (2,5,7),true,(52737/250000)⟩,
   ⟨areaIndex (0,2,3),false,(683403/1000000)⟩, ⟨areaIndex (1,5,7),true,(21413/100000)⟩, ⟨areaIndex (1,3,5),true,(221091/500000)⟩,
   ⟨areaIndex (5,7,9),true,(75323/500000)⟩, ⟨areaIndex (2,5,9),true,(97963/500000)⟩, ⟨areaIndex (3,4,8),true,(31401/250000)⟩,
   ⟨areaIndex (5,8,9),true,(36281/200000)⟩, ⟨areaIndex (2,5,8),true,(34213/250000)⟩, ⟨areaIndex (0,5,8),true,(100013/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[28, 6, 13, 42, 49, 176, 48],⟨areaIndex (0,7,9),true,(166137/1000000)⟩⟩, .regular ⟨.polynomial 45,[199, 12, 174],⟨areaIndex (0,4,5),true,(286013/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[191, 6, 2],⟨areaIndex (1,3,5),true,(112911/250000)⟩⟩, .regular ⟨.polynomial 47,[187, 185, 18],⟨areaIndex (2,3,4),true,(286091/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[188, 6, 4],⟨areaIndex (2,3,5),true,(224231/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 15, 178],⟨areaIndex (2,4,5),true,(47491/125000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 184, 179],⟨areaIndex (3,4,5),true,(77901/250000)⟩⟩, .regular ⟨.polynomial 11,[7, 183, 13],⟨areaIndex (3,5,9),true,(1213/3125)⟩⟩,
   .regular ⟨.polynomial 34,[181, 164, 27],⟨areaIndex (5,8,9),false,(438989/1000000)⟩⟩, .regular ⟨.polynomial 12,[7],⟨areaIndex (0,2,5),true,(286013/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,5),false,(172099/250000)⟩⟩, .regular ⟨.polynomial 13,[6],⟨areaIndex (3,4,5),false,(275769/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(275769/500000)⟩, ⟨areaIndex (2,3,5),false,(172099/250000)⟩, ⟨areaIndex (0,2,5),true,(286013/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(438989/1000000)⟩, ⟨areaIndex (3,5,9),true,(1213/3125)⟩, ⟨areaIndex (3,4,5),true,(77901/250000)⟩,
   ⟨areaIndex (2,4,5),true,(47491/125000)⟩, ⟨areaIndex (2,3,5),true,(224231/500000)⟩, ⟨areaIndex (2,3,4),true,(286091/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(112911/250000)⟩, ⟨areaIndex (0,4,5),true,(286013/1000000)⟩, ⟨areaIndex (0,7,9),true,(166137/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[8],⟨areaIndex (2,4,5),false,(713909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[179, 189, 12, 213, 11, 6, 43],⟨areaIndex (4,5,7),true,(68141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[180, 190, 13, 214, 212, 22, 33],⟨areaIndex (4,7,8),true,(125599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[181, 191, 14, 215, 26, 193, 24],⟨areaIndex (5,7,8),true,(104273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[181, 189, 27, 214, 216, 31, 16],⟨areaIndex (3,7,8),true,(12511/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[179, 32, 18, 206, 208, 200, 40],⟨areaIndex (2,7,9),true,(58621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 18, 20, 202, 224, 47, 222],⟨areaIndex (0,1,7),true,(173021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[8, 19, 21, 203, 8],⟨areaIndex (2,5,7),false,(225441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[9, 20, 22, 204, 16, 13],⟨areaIndex (3,4,7),true,(20431/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 194, 199, 29, 49, 223, 11],⟨areaIndex (0,2,8),true,(305959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[10, 195, 200, 30, 17, 16],⟨areaIndex (2,5,8),true,(69841/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[11, 196, 201, 31, 202, 179],⟨areaIndex (4,8,9),false,(1357/2500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(1357/2500)⟩, ⟨areaIndex (2,5,8),true,(69841/500000)⟩, ⟨areaIndex (0,2,8),true,(305959/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(20431/200000)⟩, ⟨areaIndex (2,5,7),false,(225441/500000)⟩, ⟨areaIndex (0,1,7),true,(173021/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(58621/500000)⟩, ⟨areaIndex (3,7,8),true,(12511/125000)⟩, ⟨areaIndex (5,7,8),true,(104273/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(125599/1000000)⟩, ⟨areaIndex (4,5,7),true,(68141/200000)⟩, ⟨areaIndex (2,4,5),false,(713909/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[12, 197, 202, 32, 16, 54],⟨areaIndex (5,8,9),true,(23003/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[181, 31, 196, 11, 42, 43, 216],⟨areaIndex (1,2,7),true,(2351/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[182, 1, 45, 199, 24, 38],⟨areaIndex (0,5,8),true,(101423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[3, 195, 198, 12, 229, 5, 228],⟨areaIndex (0,2,7),true,(170847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[4, 196, 199, 13, 58, 3],⟨areaIndex (5,7,9),true,(152011/1000000)⟩⟩, .regular ⟨.polynomial 15,[13, 197],⟨areaIndex (4,5,9),true,(704123/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 230, 219],⟨areaIndex (0,1,3),true,(359021/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 231, 215],⟨areaIndex (0,2,3),true,(356847/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[230, 5, 205],⟨areaIndex (0,4,5),true,(287423/1000000)⟩⟩, .regular ⟨.polynomial 48,[222, 34, 12],⟨areaIndex (1,3,4),true,(316189/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[218, 216, 13],⟨areaIndex (2,3,4),true,(57631/200000)⟩⟩, .regular ⟨.polynomial 37,[49, 12, 208],⟨areaIndex (2,4,5),true,(191379/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(191379/500000)⟩, ⟨areaIndex (2,3,4),true,(57631/200000)⟩, ⟨areaIndex (1,3,4),true,(316189/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(287423/1000000)⟩, ⟨areaIndex (0,2,3),true,(356847/1000000)⟩, ⟨areaIndex (0,1,3),true,(359021/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(704123/1000000)⟩, ⟨areaIndex (5,7,9),true,(152011/1000000)⟩, ⟨areaIndex (0,2,7),true,(170847/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(101423/1000000)⟩, ⟨areaIndex (1,2,7),true,(2351/25000)⟩, ⟨areaIndex (5,8,9),true,(23003/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 18,[218, 18, 207],⟨areaIndex (2,4,9),true,(151621/500000)⟩⟩, .regular ⟨.polynomial 19,[37, 213, 8],⟨areaIndex (3,5,9),true,(15581/40000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 214, 206],⟨areaIndex (3,8,9),true,(35761/125000)⟩⟩, .regular ⟨.polynomial 20,[24, 210, 207],⟨areaIndex (4,8,9),true,(311599/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[246, 35, 30, 235, 43],⟨areaIndex (1,2,5),true,(1999/20000)⟩⟩, .regular ⟨.polynomial 50,[0, 223, 15, 5, 21],⟨areaIndex (1,2,4),true,(100447/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[237, 4, 39, 225, 31],⟨areaIndex (1,3,9),true,(113639/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 43, 227, 36, 32],⟨areaIndex (3,4,7),true,(25647/250000)⟩⟩,
   .regular ⟨.polynomial 22,[246, 4, 242, 7, 208],⟨areaIndex (2,4,8),true,(4701/31250)⟩⟩, .regular ⟨.polynomial 24,[35, 38, 12, 40, 32],⟨areaIndex (0,3,5),true,(30539/100000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 16, 13, 53, 33],⟨areaIndex (0,5,9),true,(360973/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 22, 0, 220, 203],⟨areaIndex (0,5,8),true,(102607/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(102607/1000000)⟩, ⟨areaIndex (0,5,9),true,(360973/1000000)⟩, ⟨areaIndex (0,3,5),true,(30539/100000)⟩,
   ⟨areaIndex (2,4,8),true,(4701/31250)⟩, ⟨areaIndex (3,4,7),true,(25647/250000)⟩, ⟨areaIndex (1,3,9),true,(113639/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(100447/1000000)⟩, ⟨areaIndex (1,2,5),true,(1999/20000)⟩, ⟨areaIndex (4,8,9),true,(311599/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(35761/125000)⟩, ⟨areaIndex (3,5,9),true,(15581/40000)⟩, ⟨areaIndex (2,4,9),true,(151621/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[43, 221, 12, 226, 36],⟨areaIndex (2,5,8),true,(140159/1000000)⟩⟩, .regular ⟨.polynomial 3,[227, 19, 11, 222, 37],⟨areaIndex (5,8,9),true,(18441/100000)⟩⟩,
   .regular ⟨.polynomial 4,[228, 10, 11, 223, 41],⟨areaIndex (3,4,8),true,(6331/50000)⟩⟩, .regular ⟨.polynomial 27,[252, 21, 4, 14, 215],⟨areaIndex (2,5,9),true,(19877/100000)⟩⟩,
   .regular ⟨.polynomial 5,[22, 220, 223, 2, 28],⟨areaIndex (5,7,9),true,(30447/200000)⟩⟩, .regular ⟨.polynomial 52,[20, 10, 23, 22, 6, 19, 217],⟨areaIndex (1,3,5),true,(113503/250000)⟩⟩,
   .regular ⟨.polynomial 43,[218, 43, 21, 237, 7, 19, 24],⟨areaIndex (0,2,3),false,(84349/125000)⟩⟩, .regular ⟨.polynomial 43,[22, 238, 25, 23, 8, 20, 44],⟨areaIndex (0,4,9),true,(34683/62500)⟩⟩,
   .regular ⟨.polynomial 28,[23, 38, 26, 28, 9, 238, 220],⟨areaIndex (2,5,7),true,(213109/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 57, 239, 3, 31, 50, 46],⟨areaIndex (1,4,7),true,(124989/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[25, 234, 28, 258, 11, 14, 222],⟨areaIndex (3,5,7),true,(73423/500000)⟩⟩, .regular ⟨.polynomial 30,[27, 6, 13, 41, 49, 235, 48],⟨areaIndex (0,7,9),true,(33913/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(33913/200000)⟩, ⟨areaIndex (3,5,7),true,(73423/500000)⟩, ⟨areaIndex (1,4,7),true,(124989/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(213109/1000000)⟩, ⟨areaIndex (0,4,9),true,(34683/62500)⟩, ⟨areaIndex (0,2,3),false,(84349/125000)⟩,
   ⟨areaIndex (1,3,5),true,(113503/250000)⟩, ⟨areaIndex (5,7,9),true,(30447/200000)⟩, ⟨areaIndex (2,5,9),true,(19877/100000)⟩,
   ⟨areaIndex (3,4,8),true,(6331/50000)⟩, ⟨areaIndex (5,8,9),true,(18441/100000)⟩, ⟨areaIndex (2,5,8),true,(140159/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[260, 0, 236],⟨areaIndex (0,3,9),true,(71113/200000)⟩⟩, .regular ⟨.polynomial 45,[259, 13, 234],⟨areaIndex (0,4,5),true,(288607/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[246, 244, 18],⟨areaIndex (2,3,4),true,(72147/250000)⟩⟩, .regular ⟨.polynomial 32,[247, 6, 4],⟨areaIndex (2,3,5),true,(90591/200000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 15, 237],⟨areaIndex (2,4,5),true,(383591/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 243, 238],⟨areaIndex (3,4,5),true,(15631/50000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 242, 13],⟨areaIndex (3,5,9),true,(392081/1000000)⟩⟩, .regular ⟨.polynomial 34,[240, 223, 27],⟨areaIndex (5,8,9),false,(21903/50000)⟩⟩,
   .regular ⟨.polynomial 12,[6],⟨areaIndex (0,2,5),true,(288607/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,5),false,(34369/50000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (3,4,5),false,(109409/200000)⟩⟩, .regular ⟨.polynomial 14,[8],⟨areaIndex (2,4,5),false,(177853/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(177853/250000)⟩, ⟨areaIndex (3,4,5),false,(109409/200000)⟩, ⟨areaIndex (2,3,5),false,(34369/50000)⟩,
   ⟨areaIndex (0,2,5),true,(288607/1000000)⟩, ⟨areaIndex (5,8,9),false,(21903/50000)⟩, ⟨areaIndex (3,5,9),true,(392081/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(15631/50000)⟩, ⟨areaIndex (2,4,5),true,(383591/1000000)⟩, ⟨areaIndex (2,3,5),true,(90591/200000)⟩,
   ⟨areaIndex (2,3,4),true,(72147/250000)⟩, ⟨areaIndex (0,4,5),true,(288607/1000000)⟩, ⟨areaIndex (0,3,9),true,(71113/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[238, 248, 12, 272, 10, 6, 42],⟨areaIndex (4,5,7),true,(42859/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[239, 249, 13, 273, 271, 22, 33],⟨areaIndex (4,7,8),true,(126069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[240, 250, 14, 274, 26, 252, 24],⟨areaIndex (5,7,8),true,(20987/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[240, 248, 27, 273, 275, 31, 16],⟨areaIndex (3,7,8),true,(100721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[238, 32, 18, 265, 267, 259, 39],⟨areaIndex (2,7,9),true,(58623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 18, 20, 261, 283, 46, 281],⟨areaIndex (0,1,7),true,(87737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[8, 19, 21, 262, 8],⟨areaIndex (2,5,7),false,(223767/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[9, 20, 22, 263, 16, 13],⟨areaIndex (3,4,7),true,(103947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 253, 258, 29, 48, 282, 11],⟨areaIndex (0,2,8),true,(307993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[10, 254, 259, 30, 17, 16],⟨areaIndex (2,5,8),true,(17777/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[11, 255, 260, 31, 261, 238],⟨areaIndex (4,8,9),false,(270169/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[12, 256, 261, 32, 16, 53],⟨areaIndex (5,8,9),true,(186359/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(186359/1000000)⟩, ⟨areaIndex (4,8,9),false,(270169/500000)⟩, ⟨areaIndex (2,5,8),true,(17777/125000)⟩,
   ⟨areaIndex (0,2,8),true,(307993/1000000)⟩, ⟨areaIndex (3,4,7),true,(103947/1000000)⟩, ⟨areaIndex (2,5,7),false,(223767/500000)⟩,
   ⟨areaIndex (0,1,7),true,(87737/500000)⟩, ⟨areaIndex (2,7,9),true,(58623/500000)⟩, ⟨areaIndex (3,7,8),true,(100721/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(20987/200000)⟩, ⟨areaIndex (4,7,8),true,(126069/1000000)⟩, ⟨areaIndex (4,5,7),true,(42859/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[240, 31, 255, 11, 42, 43, 275],⟨areaIndex (1,2,7),true,(11889/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[241, 1, 45, 258, 23, 38],⟨areaIndex (0,5,8),true,(20733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[3, 254, 257, 12, 288, 5, 287],⟨areaIndex (0,2,7),true,(5361/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[4, 255, 258, 13, 57, 3],⟨areaIndex (5,7,9),true,(9579/62500)⟩⟩,
   .regular ⟨.polynomial 15,[13, 256],⟨areaIndex (4,5,9),true,(140957/200000)⟩⟩, .regular ⟨.polynomial 16,[11, 289, 278],⟨areaIndex (0,1,3),true,(180737/500000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 290, 274],⟨areaIndex (0,2,3),true,(22347/62500)⟩⟩, .regular ⟨.polynomial 35,[289, 5, 264],⟨areaIndex (0,4,5),true,(57933/200000)⟩⟩,
   .regular ⟨.polynomial 36,[276, 274, 12],⟨areaIndex (2,3,4),true,(289947/1000000)⟩⟩, .regular ⟨.polynomial 37,[48, 11, 266],⟨areaIndex (2,4,5),true,(24103/62500)⟩⟩,
   .regular ⟨.polynomial 18,[276, 17, 265],⟨areaIndex (2,4,9),true,(151623/500000)⟩⟩, .regular ⟨.polynomial 19,[36, 271, 7],⟨areaIndex (3,5,9),true,(39311/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(39311/100000)⟩, ⟨areaIndex (2,4,9),true,(151623/500000)⟩, ⟨areaIndex (2,4,5),true,(24103/62500)⟩,
   ⟨areaIndex (2,3,4),true,(289947/1000000)⟩, ⟨areaIndex (0,4,5),true,(57933/200000)⟩, ⟨areaIndex (0,2,3),true,(22347/62500)⟩,
   ⟨areaIndex (0,1,3),true,(180737/500000)⟩, ⟨areaIndex (4,5,9),true,(140957/200000)⟩, ⟨areaIndex (5,7,9),true,(9579/62500)⟩,
   ⟨areaIndex (0,2,7),true,(5361/31250)⟩, ⟨areaIndex (0,5,8),true,(20733/200000)⟩, ⟨areaIndex (1,2,7),true,(11889/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[20, 272, 264],⟨areaIndex (3,8,9),true,(286721/1000000)⟩⟩, .regular ⟨.polynomial 20,[23, 268, 265],⟨areaIndex (4,8,9),true,(312069/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[304, 37, 8, 299, 43],⟨areaIndex (0,1,9),true,(49411/500000)⟩⟩, .regular ⟨.polynomial 49,[305, 35, 30, 294, 44],⟨areaIndex (1,2,5),true,(51101/500000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 282, 15, 6, 21],⟨areaIndex (1,2,4),true,(103197/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 42, 285, 35, 31],⟨areaIndex (3,4,7),true,(52119/500000)⟩⟩,
   .regular ⟨.polynomial 22,[304, 4, 300, 7, 266],⟨areaIndex (2,4,8),true,(150611/1000000)⟩⟩, .regular ⟨.polynomial 24,[34, 37, 11, 39, 31],⟨areaIndex (0,3,5),true,(311253/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[35, 15, 12, 52, 32],⟨areaIndex (0,5,9),true,(366851/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 21, 0, 278, 261],⟨areaIndex (0,5,8),true,(26137/250000)⟩⟩,
   .regular ⟨.polynomial 26,[42, 279, 12, 284, 35],⟨areaIndex (2,5,8),true,(71283/500000)⟩⟩, .regular ⟨.polynomial 3,[285, 18, 11, 280, 36],⟨areaIndex (5,8,9),true,(93323/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(93323/500000)⟩, ⟨areaIndex (2,5,8),true,(71283/500000)⟩, ⟨areaIndex (0,5,8),true,(26137/250000)⟩,
   ⟨areaIndex (0,5,9),true,(366851/1000000)⟩, ⟨areaIndex (0,3,5),true,(311253/1000000)⟩, ⟨areaIndex (2,4,8),true,(150611/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(52119/500000)⟩, ⟨areaIndex (1,2,4),true,(103197/1000000)⟩, ⟨areaIndex (1,2,5),true,(51101/500000)⟩,
   ⟨areaIndex (0,1,9),true,(49411/500000)⟩, ⟨areaIndex (4,8,9),true,(312069/1000000)⟩, ⟨areaIndex (3,8,9),true,(286721/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 4,[286, 10, 11, 281, 40],⟨areaIndex (3,4,8),true,(63561/500000)⟩⟩, .regular ⟨.polynomial 55,[10, 14, 53, 300, 269],⟨areaIndex (0,2,9),true,(751/8000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 21, 5, 15, 274],⟨areaIndex (2,5,9),true,(6299/31250)⟩⟩, .regular ⟨.polynomial 5,[22, 279, 282, 3, 28],⟨areaIndex (5,7,9),true,(38357/250000)⟩⟩,
   .regular ⟨.polynomial 43,[276, 42, 20, 295, 7, 19, 23],⟨areaIndex (0,2,3),false,(334629/500000)⟩⟩, .regular ⟨.polynomial 43,[21, 296, 24, 22, 8, 20, 43],⟨areaIndex (0,4,9),true,(560539/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 37, 25, 27, 9, 296, 278],⟨areaIndex (2,5,7),true,(214723/1000000)⟩⟩, .regular ⟨.polynomial 8,[23, 291, 26, 315, 10, 13, 279],⟨areaIndex (3,5,7),true,(74263/500000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 4, 12, 39, 47, 292, 46],⟨areaIndex (0,7,9),true,(34389/200000)⟩⟩, .regular ⟨.polynomial 53,[317, 0, 293],⟨areaIndex (0,3,9),true,(71589/200000)⟩⟩,
   .regular ⟨.polynomial 45,[316, 12, 291],⟨areaIndex (0,4,5),true,(72637/250000)⟩⟩, .regular ⟨.polynomial 47,[303, 301, 17],⟨areaIndex (2,3,4),true,(145119/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(145119/500000)⟩, ⟨areaIndex (0,4,5),true,(72637/250000)⟩, ⟨areaIndex (0,3,9),true,(71589/200000)⟩,
   ⟨areaIndex (0,7,9),true,(34389/200000)⟩, ⟨areaIndex (3,5,7),true,(74263/500000)⟩, ⟨areaIndex (2,5,7),true,(214723/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(560539/1000000)⟩, ⟨areaIndex (0,2,3),false,(334629/500000)⟩, ⟨areaIndex (5,7,9),true,(38357/250000)⟩,
   ⟨areaIndex (2,5,9),true,(6299/31250)⟩, ⟨areaIndex (0,2,9),true,(751/8000)⟩, ⟨areaIndex (3,4,8),true,(63561/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[304, 5, 4],⟨areaIndex (2,3,5),true,(456249/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 14, 294],⟨areaIndex (2,4,5),true,(386177/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 300, 295],⟨areaIndex (3,4,5),true,(156561/500000)⟩⟩, .regular ⟨.polynomial 11,[7, 299, 11],⟨areaIndex (3,5,9),true,(197477/500000)⟩⟩,
   .regular ⟨.polynomial 34,[297, 280, 26],⟨areaIndex (5,8,9),false,(43759/100000)⟩⟩, .regular ⟨.polynomial 12,[6],⟨areaIndex (0,2,5),true,(72637/250000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,5),false,(343439/500000)⟩⟩, .regular ⟨.polynomial 13,[6],⟨areaIndex (3,4,5),false,(543751/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8],⟨areaIndex (2,4,5),false,(354881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[295, 305, 12, 329, 10, 6, 40],⟨areaIndex (4,5,7),true,(344421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[296, 306, 13, 330, 328, 21, 32],⟨areaIndex (4,7,8),true,(1974/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[297, 307, 14, 331, 25, 309, 23],⟨areaIndex (5,7,8),true,(26357/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26357/250000)⟩, ⟨areaIndex (4,7,8),true,(1974/15625)⟩, ⟨areaIndex (4,5,7),true,(344421/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(354881/500000)⟩, ⟨areaIndex (3,4,5),false,(543751/1000000)⟩, ⟨areaIndex (2,3,5),false,(343439/500000)⟩,
   ⟨areaIndex (0,2,5),true,(72637/250000)⟩, ⟨areaIndex (5,8,9),false,(43759/100000)⟩, ⟨areaIndex (3,5,9),true,(197477/500000)⟩,
   ⟨areaIndex (3,4,5),true,(156561/500000)⟩, ⟨areaIndex (2,4,5),true,(386177/1000000)⟩, ⟨areaIndex (2,3,5),true,(456249/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[297, 305, 26, 330, 332, 30, 16],⟨areaIndex (3,7,8),true,(101169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 17, 18, 317, 339, 43, 337],⟨areaIndex (0,1,7),true,(88463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[7, 18, 19, 318, 7],⟨areaIndex (2,5,7),false,(55669/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[8, 19, 20, 319, 15, 12],⟨areaIndex (3,4,7),true,(52577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[8, 309, 314, 27, 45, 338, 10],⟨areaIndex (0,2,8),true,(77377/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[9, 310, 315, 28, 16, 15],⟨areaIndex (2,5,8),true,(144083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[10, 311, 316, 29, 317, 294],⟨areaIndex (4,8,9),false,(269253/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[11, 312, 317, 30, 15, 50],⟨areaIndex (5,8,9),true,(47023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[296, 28, 311, 10, 39, 40, 331],⟨areaIndex (1,2,7),true,(1498/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[297, 1, 43, 314, 22, 36],⟨areaIndex (0,5,8),true,(105341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[3, 310, 313, 11, 344, 5, 32],⟨areaIndex (0,2,7),true,(86327/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[4, 311, 314, 12, 54, 3],⟨areaIndex (5,7,9),true,(154199/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(154199/1000000)⟩, ⟨areaIndex (0,2,7),true,(86327/500000)⟩, ⟨areaIndex (0,5,8),true,(105341/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1498/15625)⟩, ⟨areaIndex (5,8,9),true,(47023/250000)⟩, ⟨areaIndex (4,8,9),false,(269253/500000)⟩,
   ⟨areaIndex (2,5,8),true,(144083/1000000)⟩, ⟨areaIndex (0,2,8),true,(77377/250000)⟩, ⟨areaIndex (3,4,7),true,(52577/500000)⟩,
   ⟨areaIndex (2,5,7),false,(55669/125000)⟩, ⟨areaIndex (0,1,7),true,(88463/500000)⟩, ⟨areaIndex (3,7,8),true,(101169/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[12, 312],⟨areaIndex (4,5,9),true,(352639/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 345, 334],⟨areaIndex (0,1,3),true,(181463/500000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 346, 330],⟨areaIndex (0,2,3),true,(179327/500000)⟩⟩, .regular ⟨.polynomial 35,[345, 5, 320],⟨areaIndex (0,4,5),true,(291341/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[332, 330, 12],⟨areaIndex (2,3,4),true,(145577/500000)⟩⟩, .regular ⟨.polynomial 37,[46, 11, 322],⟨areaIndex (2,4,5),true,(193847/500000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 326, 6],⟨areaIndex (3,5,9),true,(15829/40000)⟩⟩, .regular ⟨.polynomial 39,[18, 327, 319],⟨areaIndex (3,8,9),true,(287169/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 323, 320],⟨areaIndex (4,8,9),true,(19521/62500)⟩⟩, .regular ⟨.polynomial 54,[359, 35, 7, 43, 40],⟨areaIndex (0,1,9),true,(50323/500000)⟩⟩,
   .regular ⟨.polynomial 49,[360, 33, 28, 349, 41],⟨areaIndex (1,2,5),true,(51887/500000)⟩⟩, .regular ⟨.polynomial 50,[0, 337, 14, 5, 20],⟨areaIndex (1,2,4),true,(10513/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(10513/100000)⟩, ⟨areaIndex (1,2,5),true,(51887/500000)⟩, ⟨areaIndex (0,1,9),true,(50323/500000)⟩,
   ⟨areaIndex (4,8,9),true,(19521/62500)⟩, ⟨areaIndex (3,8,9),true,(287169/1000000)⟩, ⟨areaIndex (3,5,9),true,(15829/40000)⟩,
   ⟨areaIndex (2,4,5),true,(193847/500000)⟩, ⟨areaIndex (2,3,4),true,(145577/500000)⟩, ⟨areaIndex (0,4,5),true,(291341/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(179327/500000)⟩, ⟨areaIndex (0,1,3),true,(181463/500000)⟩, ⟨areaIndex (4,5,9),true,(352639/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 40,[7, 40, 340, 33, 29],⟨areaIndex (3,4,7),true,(13169/125000)⟩⟩, .regular ⟨.polynomial 22,[359, 4, 355, 62, 321],⟨areaIndex (2,4,8),true,(150713/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 35, 10, 37, 29],⟨areaIndex (0,3,5),true,(315459/1000000)⟩⟩, .regular ⟨.polynomial 25,[33, 14, 11, 48, 30],⟨areaIndex (0,5,9),true,(371451/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 20, 0, 333, 316],⟨areaIndex (0,5,8),true,(53013/500000)⟩⟩, .regular ⟨.polynomial 26,[40, 334, 11, 339, 33],⟨areaIndex (2,5,8),true,(144343/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[340, 17, 11, 335, 34],⟨areaIndex (5,8,9),true,(188309/1000000)⟩⟩, .regular ⟨.polynomial 4,[341, 10, 11, 336, 38],⟨areaIndex (3,4,8),true,(127411/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 69, 50, 355, 324],⟨areaIndex (0,2,9),true,(11889/125000)⟩⟩, .regular ⟨.polynomial 27,[0, 20, 5, 70, 329],⟨areaIndex (2,5,9),true,(204197/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[21, 334, 337, 3, 27],⟨areaIndex (5,7,9),true,(77161/500000)⟩⟩, .regular ⟨.polynomial 43,[331, 40, 19, 350, 7, 18, 22],⟨areaIndex (0,2,3),false,(83177/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(83177/125000)⟩, ⟨areaIndex (5,7,9),true,(77161/500000)⟩, ⟨areaIndex (2,5,9),true,(204197/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(11889/125000)⟩, ⟨areaIndex (3,4,8),true,(127411/1000000)⟩, ⟨areaIndex (5,8,9),true,(188309/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(144343/1000000)⟩, ⟨areaIndex (0,5,8),true,(53013/500000)⟩, ⟨areaIndex (0,5,9),true,(371451/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(315459/1000000)⟩, ⟨areaIndex (2,4,8),true,(150713/1000000)⟩, ⟨areaIndex (3,4,7),true,(13169/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 43,[20, 351, 23, 21, 8, 19, 41],⟨areaIndex (0,4,9),true,(282579/500000)⟩⟩, .regular ⟨.polynomial 28,[333, 34, 21, 92, 9, 351, 24],⟨areaIndex (0,2,7),false,(91671/200000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 93, 25, 27, 10, 352, 334],⟨areaIndex (2,5,7),true,(54103/250000)⟩⟩, .regular ⟨.polynomial 8,[23, 347, 26, 371, 11, 14, 335],⟨areaIndex (3,5,7),true,(14977/100000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 5, 13, 95, 46, 348, 45],⟨areaIndex (0,7,9),true,(34753/200000)⟩⟩, .regular ⟨.polynomial 53,[373, 0, 349],⟨areaIndex (0,3,9),true,(71953/200000)⟩⟩,
   .regular ⟨.polynomial 45,[372, 13, 347],⟨areaIndex (0,4,5),true,(146013/500000)⟩⟩, .regular ⟨.polynomial 47,[359, 357, 18],⟨areaIndex (2,3,4),true,(36419/125000)⟩⟩,
   .regular ⟨.polynomial 32,[360, 5, 4],⟨areaIndex (2,3,5),true,(229591/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 15, 350],⟨areaIndex (2,4,5),true,(48507/125000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 356, 351],⟨areaIndex (3,4,5),true,(313411/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 355, 12],⟨areaIndex (3,5,9),true,(99273/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(99273/250000)⟩, ⟨areaIndex (3,4,5),true,(313411/1000000)⟩, ⟨areaIndex (2,4,5),true,(48507/125000)⟩,
   ⟨areaIndex (2,3,5),true,(229591/500000)⟩, ⟨areaIndex (2,3,4),true,(36419/125000)⟩, ⟨areaIndex (0,4,5),true,(146013/500000)⟩,
   ⟨areaIndex (0,3,9),true,(71953/200000)⟩, ⟨areaIndex (0,7,9),true,(34753/200000)⟩, ⟨areaIndex (3,5,7),true,(14977/100000)⟩,
   ⟨areaIndex (2,5,7),true,(54103/250000)⟩, ⟨areaIndex (0,2,7),false,(91671/200000)⟩, ⟨areaIndex (0,4,9),true,(282579/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 34,[353, 336, 27],⟨areaIndex (5,8,9),false,(437323/1000000)⟩⟩, .regular ⟨.polynomial 12,[6],⟨areaIndex (0,2,5),true,(146013/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,5),false,(686589/1000000)⟩⟩, .regular ⟨.polynomial 13,[6],⟨areaIndex (3,4,5),false,(270409/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8],⟨areaIndex (2,4,5),false,(88581/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[351, 361, 12, 385, 10, 6, 40],⟨areaIndex (4,5,7),true,(86393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[352, 362, 13, 386, 384, 22, 33],⟨areaIndex (4,7,8),true,(12651/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[353, 363, 14, 387, 26, 365, 24],⟨areaIndex (5,7,8),true,(105799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[353, 361, 27, 386, 388, 31, 16],⟨areaIndex (3,7,8),true,(25373/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 17, 18, 373, 395, 43, 393],⟨areaIndex (0,1,7),true,(1113/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[7, 18, 19, 374, 7],⟨areaIndex (2,5,7),false,(443819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[8, 19, 20, 375, 15, 12],⟨areaIndex (3,4,7),true,(53003/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(53003/500000)⟩, ⟨areaIndex (2,5,7),false,(443819/1000000)⟩, ⟨areaIndex (0,1,7),true,(1113/6250)⟩,
   ⟨areaIndex (3,7,8),true,(25373/250000)⟩, ⟨areaIndex (5,7,8),true,(105799/1000000)⟩, ⟨areaIndex (4,7,8),true,(12651/100000)⟩,
   ⟨areaIndex (4,5,7),true,(86393/250000)⟩, ⟨areaIndex (2,4,5),false,(88581/125000)⟩, ⟨areaIndex (3,4,5),false,(270409/500000)⟩,
   ⟨areaIndex (2,3,5),false,(686589/1000000)⟩, ⟨areaIndex (0,2,5),true,(146013/500000)⟩, ⟨areaIndex (5,8,9),false,(437323/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[8, 365, 370, 28, 45, 394, 10],⟨areaIndex (0,2,8),true,(31077/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[9, 366, 371, 29, 16, 15],⟨areaIndex (2,5,8),true,(36423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[10, 367, 372, 30, 373, 350],⟨areaIndex (4,8,9),false,(536857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[11, 368, 373, 31, 15, 50],⟨areaIndex (5,8,9),true,(37913/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[352, 29, 367, 10, 40, 41, 387],⟨areaIndex (1,2,7),true,(9641/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[353, 1, 44, 370, 22, 37],⟨areaIndex (0,5,8),true,(106689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[3, 366, 369, 11, 400, 5, 33],⟨areaIndex (0,2,7),true,(173923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[4, 367, 370, 12, 54, 3],⟨areaIndex (5,7,9),true,(77507/500000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 368],⟨areaIndex (4,5,9),true,(705649/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 401, 390],⟨areaIndex (0,1,3),true,(4551/12500)⟩⟩,
   .regular ⟨.polynomial 17,[3, 402, 386],⟨areaIndex (0,2,3),true,(359923/1000000)⟩⟩, .regular ⟨.polynomial 35,[401, 5, 376],⟨areaIndex (0,4,5),true,(292689/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(292689/1000000)⟩, ⟨areaIndex (0,2,3),true,(359923/1000000)⟩, ⟨areaIndex (0,1,3),true,(4551/12500)⟩,
   ⟨areaIndex (4,5,9),true,(705649/1000000)⟩, ⟨areaIndex (5,7,9),true,(77507/500000)⟩, ⟨areaIndex (0,2,7),true,(173923/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(106689/1000000)⟩, ⟨areaIndex (1,2,7),true,(9641/100000)⟩, ⟨areaIndex (5,8,9),true,(37913/200000)⟩,
   ⟨areaIndex (4,8,9),false,(536857/1000000)⟩, ⟨areaIndex (2,5,8),true,(36423/250000)⟩, ⟨areaIndex (0,2,8),true,(31077/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 36,[388, 386, 12],⟨areaIndex (2,3,4),true,(146003/500000)⟩⟩, .regular ⟨.polynomial 37,[47, 11, 378],⟨areaIndex (2,4,5),true,(77881/200000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 382, 6],⟨areaIndex (3,5,9),true,(49723/125000)⟩⟩, .regular ⟨.polynomial 39,[18, 383, 375],⟨areaIndex (3,8,9),true,(71873/250000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 379, 376],⟨areaIndex (4,8,9),true,(31251/100000)⟩⟩, .regular ⟨.polynomial 54,[415, 35, 7, 44, 41],⟨areaIndex (0,1,9),true,(102321/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[416, 39, 28, 13, 40],⟨areaIndex (1,2,5),true,(52667/500000)⟩⟩, .regular ⟨.polynomial 50,[0, 393, 14, 5, 20],⟨areaIndex (1,2,4),true,(106661/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 40, 396, 33, 29],⟨areaIndex (3,4,7),true,(106149/1000000)⟩⟩, .regular ⟨.polynomial 22,[415, 4, 411, 118, 377],⟨areaIndex (2,4,8),true,(150779/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 35, 10, 37, 29],⟨areaIndex (0,3,5),true,(159403/500000)⟩⟩, .regular ⟨.polynomial 25,[33, 14, 11, 49, 30],⟨areaIndex (0,5,9),true,(46891/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(46891/125000)⟩, ⟨areaIndex (0,3,5),true,(159403/500000)⟩, ⟨areaIndex (2,4,8),true,(150779/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(106149/1000000)⟩, ⟨areaIndex (1,2,4),true,(106661/1000000)⟩, ⟨areaIndex (1,2,5),true,(52667/500000)⟩,
   ⟨areaIndex (0,1,9),true,(102321/1000000)⟩, ⟨areaIndex (4,8,9),true,(31251/100000)⟩, ⟨areaIndex (3,8,9),true,(71873/250000)⟩,
   ⟨areaIndex (3,5,9),true,(49723/125000)⟩, ⟨areaIndex (2,4,5),true,(77881/200000)⟩, ⟨areaIndex (2,3,4),true,(146003/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 41,[12, 20, 0, 389, 372],⟨areaIndex (0,5,8),true,(26811/250000)⟩⟩, .regular ⟨.polynomial 26,[40, 390, 11, 395, 33],⟨areaIndex (2,5,8),true,(36481/250000)⟩⟩,
   .regular ⟨.polynomial 3,[396, 17, 11, 391, 34],⟨areaIndex (5,8,9),true,(47437/250000)⟩⟩, .regular ⟨.polynomial 4,[397, 10, 11, 392, 38],⟨areaIndex (3,4,8),true,(63797/500000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 125, 51, 411, 380],⟨areaIndex (0,2,9),true,(96191/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 20, 5, 126, 385],⟨areaIndex (2,5,9),true,(206369/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[21, 390, 393, 3, 27],⟨areaIndex (5,7,9),true,(15511/100000)⟩⟩, .regular ⟨.polynomial 43,[387, 40, 19, 406, 7, 18, 22],⟨areaIndex (0,2,3),false,(662557/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 407, 23, 21, 8, 19, 41],⟨areaIndex (0,4,9),true,(569101/1000000)⟩⟩, .regular ⟨.polynomial 28,[389, 34, 21, 148, 9, 407, 24],⟨areaIndex (0,2,7),false,(455493/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 149, 25, 27, 10, 408, 390],⟨areaIndex (2,5,7),true,(21807/100000)⟩⟩, .regular ⟨.polynomial 8,[23, 403, 26, 427, 11, 14, 391],⟨areaIndex (3,5,7),true,(37683/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(37683/250000)⟩, ⟨areaIndex (2,5,7),true,(21807/100000)⟩, ⟨areaIndex (0,2,7),false,(455493/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(569101/1000000)⟩, ⟨areaIndex (0,2,3),false,(662557/1000000)⟩, ⟨areaIndex (5,7,9),true,(15511/100000)⟩,
   ⟨areaIndex (2,5,9),true,(206369/1000000)⟩, ⟨areaIndex (0,2,9),true,(96191/1000000)⟩, ⟨areaIndex (3,4,8),true,(63797/500000)⟩,
   ⟨areaIndex (5,8,9),true,(47437/250000)⟩, ⟨areaIndex (2,5,8),true,(36481/250000)⟩, ⟨areaIndex (0,5,8),true,(26811/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 30,[25, 5, 13, 151, 46, 404, 45],⟨areaIndex (0,7,9),true,(43827/250000)⟩⟩, .regular ⟨.polynomial 53,[429, 0, 405],⟨areaIndex (0,3,9),true,(90327/250000)⟩⟩,
   .regular ⟨.polynomial 45,[428, 13, 403],⟨areaIndex (0,4,5),true,(73311/250000)⟩⟩, .regular ⟨.polynomial 47,[415, 413, 18],⟨areaIndex (2,3,4),true,(292149/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[416, 5, 4],⟨areaIndex (2,3,5),true,(230901/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 15, 406],⟨areaIndex (2,4,5),true,(389703/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 412, 407],⟨areaIndex (3,4,5),true,(156797/500000)⟩⟩, .regular ⟨.polynomial 11,[7, 411, 12],⟨areaIndex (3,5,9),true,(199421/500000)⟩⟩,
   .regular ⟨.polynomial 34,[409, 392, 27],⟨areaIndex (5,8,9),false,(437149/1000000)⟩⟩, .regular ⟨.polynomial 12,[6],⟨areaIndex (0,2,5),true,(73311/250000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,5),false,(343203/500000)⟩⟩, .regular ⟨.polynomial 13,[6],⟨areaIndex (3,4,5),false,(269099/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(269099/500000)⟩, ⟨areaIndex (2,3,5),false,(343203/500000)⟩, ⟨areaIndex (0,2,5),true,(73311/250000)⟩,
   ⟨areaIndex (5,8,9),false,(437149/1000000)⟩, ⟨areaIndex (3,5,9),true,(199421/500000)⟩, ⟨areaIndex (3,4,5),true,(156797/500000)⟩,
   ⟨areaIndex (2,4,5),true,(389703/1000000)⟩, ⟨areaIndex (2,3,5),true,(230901/500000)⟩, ⟨areaIndex (2,3,4),true,(292149/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(73311/250000)⟩, ⟨areaIndex (0,3,9),true,(90327/250000)⟩, ⟨areaIndex (0,7,9),true,(43827/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 14,[8],⟨areaIndex (2,4,5),false,(707851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[407, 417, 12, 441, 10, 6, 40],⟨areaIndex (4,5,7),true,(346501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[408, 418, 13, 442, 440, 22, 33],⟨areaIndex (4,7,8),true,(126639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[409, 419, 14, 443, 26, 421, 24],⟨areaIndex (5,7,8),true,(106113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[409, 417, 27, 442, 444, 31, 16],⟨areaIndex (3,7,8),true,(101737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 17, 18, 429, 451, 43, 449],⟨areaIndex (0,1,7),true,(179121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[7, 18, 19, 430, 7],⟨areaIndex (2,5,7),false,(221337/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[8, 19, 20, 431, 15, 12],⟨areaIndex (3,4,7),true,(106643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[9, 20, 21, 432, 7, 8],⟨areaIndex (4,5,7),false,(558047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[8, 422, 31, 35, 28, 413, 412],⟨areaIndex (0,8,9),false,(93983/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[10, 423, 428, 30, 47, 452, 12],⟨areaIndex (0,2,8),true,(155939/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[11, 424, 429, 31, 18, 17],⟨areaIndex (2,5,8),true,(147139/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(147139/1000000)⟩, ⟨areaIndex (0,2,8),true,(155939/500000)⟩, ⟨areaIndex (0,8,9),false,(93983/125000)⟩,
   ⟨areaIndex (4,5,7),false,(558047/1000000)⟩, ⟨areaIndex (3,4,7),true,(106643/1000000)⟩, ⟨areaIndex (2,5,7),false,(221337/500000)⟩,
   ⟨areaIndex (0,1,7),true,(179121/1000000)⟩, ⟨areaIndex (3,7,8),true,(101737/1000000)⟩, ⟨areaIndex (5,7,8),true,(106113/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(126639/1000000)⟩, ⟨areaIndex (4,5,7),true,(346501/1000000)⟩, ⟨areaIndex (2,4,5),false,(707851/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[12, 425, 430, 32, 431, 408],⟨areaIndex (4,8,9),false,(66921/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[13, 426, 431, 33, 17, 52],⟨areaIndex (5,8,9),true,(95427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 10, 11, 427, 159, 32, 177],⟨areaIndex (2,8,9),true,(86419/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[411, 32, 426, 13, 43, 44, 446],⟨areaIndex (1,2,7),true,(31/320)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[412, 2, 47, 429, 25, 40],⟨areaIndex (0,5,8),true,(107817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[4, 425, 428, 14, 459, 6, 36],⟨areaIndex (0,2,7),true,(87519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[5, 426, 429, 15, 57, 4],⟨areaIndex (5,7,9),true,(155733/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 427],⟨areaIndex (4,5,9),true,(705963/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 460, 449],⟨areaIndex (0,1,3),true,(365121/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 461, 445],⟨areaIndex (0,2,3),true,(180519/500000)⟩⟩,
   .regular ⟨.polynomial 35,[460, 5, 435],⟨areaIndex (0,4,5),true,(293817/1000000)⟩⟩, .regular ⟨.polynomial 36,[447, 445, 15],⟨areaIndex (2,3,4),true,(292643/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(292643/1000000)⟩, ⟨areaIndex (0,4,5),true,(293817/1000000)⟩, ⟨areaIndex (0,2,3),true,(180519/500000)⟩,
   ⟨areaIndex (0,1,3),true,(365121/1000000)⟩, ⟨areaIndex (4,5,9),true,(705963/1000000)⟩, ⟨areaIndex (5,7,9),true,(155733/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(87519/500000)⟩, ⟨areaIndex (0,5,8),true,(107817/1000000)⟩, ⟨areaIndex (1,2,7),true,(31/320)⟩,
   ⟨areaIndex (2,8,9),true,(86419/500000)⟩, ⟨areaIndex (5,8,9),true,(95427/500000)⟩, ⟨areaIndex (4,8,9),false,(66921/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 37,[50, 12, 437],⟨areaIndex (2,4,5),true,(195459/500000)⟩⟩, .regular ⟨.polynomial 19,[37, 441, 6],⟨areaIndex (3,5,9),true,(79893/200000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 442, 434],⟨areaIndex (3,8,9),true,(287737/1000000)⟩⟩, .regular ⟨.polynomial 20,[24, 438, 435],⟨areaIndex (4,8,9),true,(312639/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[474, 38, 7, 47, 44],⟨areaIndex (0,1,9),true,(103723/1000000)⟩⟩, .regular ⟨.polynomial 56,[475, 42, 31, 13, 43],⟨areaIndex (1,2,5),true,(106891/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 452, 14, 5, 23],⟨areaIndex (1,2,4),true,(21601/200000)⟩⟩, .regular ⟨.polynomial 40,[7, 43, 455, 36, 32],⟨areaIndex (3,4,7),true,(106751/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[34, 37, 9, 39, 31],⟨areaIndex (0,3,5),true,(321599/1000000)⟩⟩, .regular ⟨.polynomial 25,[35, 13, 10, 51, 32],⟨areaIndex (0,5,9),true,(189061/500000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 20, 0, 447, 430],⟨areaIndex (0,5,8),true,(54139/500000)⟩⟩, .regular ⟨.polynomial 26,[42, 448, 10, 453, 35],⟨areaIndex (2,5,8),true,(147349/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(147349/1000000)⟩, ⟨areaIndex (0,5,8),true,(54139/500000)⟩, ⟨areaIndex (0,5,9),true,(189061/500000)⟩,
   ⟨areaIndex (0,3,5),true,(321599/1000000)⟩, ⟨areaIndex (3,4,7),true,(106751/1000000)⟩, ⟨areaIndex (1,2,4),true,(21601/200000)⟩,
   ⟨areaIndex (1,2,5),true,(106891/1000000)⟩, ⟨areaIndex (0,1,9),true,(103723/1000000)⟩, ⟨areaIndex (4,8,9),true,(312639/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(287737/1000000)⟩, ⟨areaIndex (3,5,9),true,(79893/200000)⟩, ⟨areaIndex (2,4,5),true,(195459/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 3,[454, 16, 10, 449, 36],⟨areaIndex (5,8,9),true,(23877/125000)⟩⟩, .regular ⟨.polynomial 57,[26, 9, 475, 22, 27],⟨areaIndex (2,4,8),true,(151063/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[456, 10, 11, 451, 41],⟨areaIndex (3,4,8),true,(5109/40000)⟩⟩, .regular ⟨.polynomial 55,[10, 184, 54, 470, 439],⟨areaIndex (0,2,9),true,(48551/500000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 20, 6, 185, 444],⟨areaIndex (2,5,9),true,(41633/200000)⟩⟩, .regular ⟨.polynomial 5,[21, 449, 452, 4, 28],⟨areaIndex (5,7,9),true,(19477/125000)⟩⟩,
   .regular ⟨.polynomial 28,[446, 35, 19, 205, 8, 464, 22],⟨areaIndex (0,2,7),false,(453281/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 206, 23, 25, 9, 465, 447],⟨areaIndex (2,5,7),true,(219493/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 460, 24, 484, 10, 12, 448],⟨areaIndex (3,5,7),true,(9469/62500)⟩⟩, .regular ⟨.polynomial 30,[23, 3, 12, 208, 47, 461, 46],⟨areaIndex (0,7,9),true,(8831/50000)⟩⟩,
   .regular ⟨.polynomial 45,[484, 11, 459],⟨areaIndex (0,4,5),true,(147139/500000)⟩⟩, .regular ⟨.polynomial 47,[471, 469, 15],⟨areaIndex (2,3,4),true,(292751/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(292751/1000000)⟩, ⟨areaIndex (0,4,5),true,(147139/500000)⟩, ⟨areaIndex (0,7,9),true,(8831/50000)⟩,
   ⟨areaIndex (3,5,7),true,(9469/62500)⟩, ⟨areaIndex (2,5,7),true,(219493/1000000)⟩, ⟨areaIndex (0,2,7),false,(453281/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(19477/125000)⟩, ⟨areaIndex (2,5,9),true,(41633/200000)⟩, ⟨areaIndex (0,2,9),true,(48551/500000)⟩,
   ⟨areaIndex (3,4,8),true,(5109/40000)⟩, ⟨areaIndex (2,4,8),true,(151063/1000000)⟩, ⟨areaIndex (5,8,9),true,(23877/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 32,[472, 4, 3],⟨areaIndex (2,3,5),true,(463997/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 13, 462],⟨areaIndex (2,4,5),true,(97853/250000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 468, 463],⟨areaIndex (3,4,5),true,(12549/40000)⟩⟩, .regular ⟨.polynomial 11,[6, 467, 9],⟨areaIndex (3,5,9),true,(1251/3125)⟩⟩,
   .regular ⟨.polynomial 34,[465, 448, 24],⟨areaIndex (5,8,9),false,(21851/50000)⟩⟩, .regular ⟨.polynomial 12,[6],⟨areaIndex (0,2,5),true,(147139/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,5),false,(27451/40000)⟩⟩, .regular ⟨.polynomial 13,[6],⟨areaIndex (3,4,5),false,(536003/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8],⟨areaIndex (2,4,5),false,(707249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[463, 473, 11, 497, 10, 6, 37],⟨areaIndex (4,5,7),true,(173641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[464, 474, 12, 498, 496, 19, 30],⟨areaIndex (4,7,8),true,(126741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[465, 475, 13, 499, 24, 477, 22],⟨areaIndex (5,7,8),true,(21277/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(21277/200000)⟩, ⟨areaIndex (4,7,8),true,(126741/1000000)⟩, ⟨areaIndex (4,5,7),true,(173641/500000)⟩,
   ⟨areaIndex (2,4,5),false,(707249/1000000)⟩, ⟨areaIndex (3,4,5),false,(536003/1000000)⟩, ⟨areaIndex (2,3,5),false,(27451/40000)⟩,
   ⟨areaIndex (0,2,5),true,(147139/500000)⟩, ⟨areaIndex (5,8,9),false,(21851/50000)⟩, ⟨areaIndex (3,5,9),true,(1251/3125)⟩,
   ⟨areaIndex (3,4,5),true,(12549/40000)⟩, ⟨areaIndex (2,4,5),true,(97853/250000)⟩, ⟨areaIndex (2,3,5),true,(463997/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[465, 473, 25, 498, 500, 28, 15],⟨areaIndex (3,7,8),true,(101931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[6, 16, 17, 485, 6],⟨areaIndex (2,5,7),false,(441771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[7, 17, 18, 486, 14, 11],⟨areaIndex (3,4,7),true,(53571/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[7, 476, 481, 24, 41, 505, 9],⟨areaIndex (0,2,8),true,(312823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[8, 477, 482, 25, 15, 14],⟨areaIndex (2,5,8),true,(148419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[9, 478, 483, 26, 484, 461],⟨areaIndex (4,8,9),false,(53411/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[10, 479, 484, 27, 14, 46],⟨areaIndex (5,8,9),true,(191947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[463, 25, 478, 9, 36, 37, 498],⟨areaIndex (1,2,7),true,(97307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[464, 1, 40, 481, 21, 34],⟨areaIndex (0,5,8),true,(27191/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[3, 477, 480, 10, 511, 5, 29],⟨areaIndex (0,2,7),true,(87991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[4, 478, 481, 11, 50, 3],⟨areaIndex (5,7,9),true,(31269/200000)⟩⟩, .regular ⟨.polynomial 15,[11, 479],⟨areaIndex (4,5,9),true,(141247/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(141247/200000)⟩, ⟨areaIndex (5,7,9),true,(31269/200000)⟩, ⟨areaIndex (0,2,7),true,(87991/500000)⟩,
   ⟨areaIndex (0,5,8),true,(27191/250000)⟩, ⟨areaIndex (1,2,7),true,(97307/1000000)⟩, ⟨areaIndex (5,8,9),true,(191947/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(53411/100000)⟩, ⟨areaIndex (2,5,8),true,(148419/1000000)⟩, ⟨areaIndex (0,2,8),true,(312823/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(53571/500000)⟩, ⟨areaIndex (2,5,7),false,(441771/1000000)⟩, ⟨areaIndex (3,7,8),true,(101931/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 17,[2, 512, 496],⟨areaIndex (0,2,3),true,(180991/500000)⟩⟩, .regular ⟨.polynomial 35,[511, 4, 486],⟨areaIndex (0,4,5),true,(73691/250000)⟩⟩,
   .regular ⟨.polynomial 36,[498, 496, 11],⟨areaIndex (2,3,4),true,(146571/500000)⟩⟩, .regular ⟨.polynomial 37,[37, 10, 488],⟨areaIndex (2,4,5),true,(196241/500000)⟩⟩,
   .regular ⟨.polynomial 19,[31, 492, 5],⟨areaIndex (3,5,9),true,(400849/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 493, 485],⟨areaIndex (3,8,9),true,(287931/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 489, 486],⟨areaIndex (4,8,9),true,(312741/1000000)⟩⟩, .regular ⟨.polynomial 56,[525, 35, 25, 11, 36],⟨areaIndex (1,2,5),true,(54103/500000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 502, 12, 4, 18],⟨areaIndex (1,2,4),true,(109229/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 36, 505, 30, 26],⟨areaIndex (3,4,7),true,(107229/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 31, 8, 33, 25],⟨areaIndex (0,3,5),true,(323919/1000000)⟩⟩, .regular ⟨.polynomial 25,[29, 11, 9, 42, 26],⟨areaIndex (0,5,9),true,(190307/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(190307/500000)⟩, ⟨areaIndex (0,3,5),true,(323919/1000000)⟩, ⟨areaIndex (3,4,7),true,(107229/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(109229/1000000)⟩, ⟨areaIndex (1,2,5),true,(54103/500000)⟩, ⟨areaIndex (4,8,9),true,(312741/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(287931/1000000)⟩, ⟨areaIndex (3,5,9),true,(400849/1000000)⟩, ⟨areaIndex (2,4,5),true,(196241/500000)⟩,
   ⟨areaIndex (2,3,4),true,(146571/500000)⟩, ⟨areaIndex (0,4,5),true,(73691/250000)⟩, ⟨areaIndex (0,2,3),true,(180991/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 41,[10, 17, 0, 497, 480],⟨areaIndex (0,5,8),true,(109149/1000000)⟩⟩, .regular ⟨.polynomial 3,[503, 13, 8, 498, 29],⟨areaIndex (5,8,9),true,(96043/500000)⟩⟩,
   .regular ⟨.polynomial 4,[504, 7, 8, 499, 33],⟨areaIndex (3,4,8),true,(5113/40000)⟩⟩, .regular ⟨.polynomial 5,[15, 495, 498, 1, 21],⟨areaIndex (5,7,9),true,(2444/15625)⟩⟩,
   .regular ⟨.polynomial 58,[30, 24, 44, 526, 510, 3, 31],⟨areaIndex (0,7,8),true,(196821/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 512, 17, 16, 5, 14, 34],⟨areaIndex (0,4,9),true,(575033/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 253, 18, 20, 6, 512, 494],⟨areaIndex (2,5,7),true,(110347/500000)⟩⟩, .regular ⟨.polynomial 8,[17, 507, 19, 531, 7, 9, 495],⟨areaIndex (3,5,7),true,(152141/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 4, 9, 255, 38, 508, 37],⟨areaIndex (0,7,9),true,(177721/1000000)⟩⟩, .regular ⟨.polynomial 53,[533, 0, 509],⟨areaIndex (0,3,9),true,(363721/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[532, 9, 507],⟨areaIndex (0,4,5),true,(295149/1000000)⟩⟩, .regular ⟨.polynomial 47,[519, 517, 13],⟨areaIndex (2,3,4),true,(293229/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(293229/1000000)⟩, ⟨areaIndex (0,4,5),true,(295149/1000000)⟩, ⟨areaIndex (0,3,9),true,(363721/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(177721/1000000)⟩, ⟨areaIndex (3,5,7),true,(152141/1000000)⟩, ⟨areaIndex (2,5,7),true,(110347/500000)⟩,
   ⟨areaIndex (0,4,9),true,(575033/1000000)⟩, ⟨areaIndex (0,7,8),true,(196821/1000000)⟩, ⟨areaIndex (5,7,9),true,(2444/15625)⟩,
   ⟨areaIndex (3,4,8),true,(5113/40000)⟩, ⟨areaIndex (5,8,9),true,(96043/500000)⟩, ⟨areaIndex (0,5,8),true,(109149/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 32,[520, 5, 4],⟨areaIndex (2,3,5),true,(93167/200000)⟩⟩, .regular ⟨.polynomial 10,[10, 515, 510],⟨areaIndex (3,4,5),true,(12553/40000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 514, 10],⟨areaIndex (3,5,9),true,(401557/1000000)⟩⟩, .regular ⟨.polynomial 12,[4],⟨areaIndex (0,2,5),true,(295149/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,3,5),false,(27447/40000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (3,4,5),false,(106833/200000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (2,4,5),false,(706771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[509, 519, 10, 543, 8, 5, 31],⟨areaIndex (4,5,7),true,(69587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[510, 520, 11, 544, 542, 17, 25],⟨areaIndex (4,7,8),true,(5073/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[503, 516, 268, 527, 5, 10, 21],⟨areaIndex (0,5,7),true,(76799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[4, 519, 524, 19, 12, 16, 22],⟨areaIndex (0,8,9),true,(404553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[5, 520, 525, 20, 11, 4],⟨areaIndex (2,4,8),false,(409617/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(409617/1000000)⟩, ⟨areaIndex (0,8,9),true,(404553/1000000)⟩, ⟨areaIndex (0,5,7),true,(76799/250000)⟩,
   ⟨areaIndex (4,7,8),true,(5073/40000)⟩, ⟨areaIndex (4,5,7),true,(69587/200000)⟩, ⟨areaIndex (2,4,5),false,(706771/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(106833/200000)⟩, ⟨areaIndex (2,3,5),false,(27447/40000)⟩, ⟨areaIndex (0,2,5),true,(295149/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(401557/1000000)⟩, ⟨areaIndex (3,4,5),true,(12553/40000)⟩, ⟨areaIndex (2,3,5),true,(93167/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[6, 521, 526, 21, 527, 504],⟨areaIndex (4,8,9),false,(66631/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[7, 522, 527, 22, 10, 37],⟨areaIndex (5,8,9),true,(19287/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[506, 22, 521, 6, 29, 30, 541],⟨areaIndex (1,2,7),true,(9769/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[507, 1, 32, 524, 16, 27],⟨areaIndex (0,5,8),true,(2739/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[3, 520, 523, 7, 40, 2],⟨areaIndex (5,7,9),true,(31373/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(31373/200000)⟩, ⟨areaIndex (0,5,8),true,(2739/25000)⟩, ⟨areaIndex (1,2,7),true,(9769/100000)⟩,
   ⟨areaIndex (5,8,9),true,(19287/100000)⟩, ⟨areaIndex (4,8,9),false,(66631/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(295149/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(363721/1000000)⟩, ⟨areaIndex (0,4,5),true,(295149/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(76799/250000)⟩, ⟨areaIndex (0,5,8),true,(2739/25000)⟩, ⟨areaIndex (0,5,9),true,(190307/500000)⟩,
   ⟨areaIndex (0,7,8),true,(196821/1000000)⟩, ⟨areaIndex (0,7,9),true,(177721/1000000)⟩, ⟨areaIndex (0,8,9),true,(404553/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(9769/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(27447/40000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(706771/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(409617/1000000)⟩, ⟨areaIndex (2,4,9),true,(151623/500000)⟩,
   ⟨areaIndex (3,4,5),true,(12553/40000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(401557/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(287931/1000000)⟩, ⟨areaIndex (4,5,7),true,(69587/200000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(141247/200000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(312741/1000000)⟩, ⟨areaIndex (5,7,9),true,(31373/200000)⟩, ⟨areaIndex (5,8,9),true,(19287/100000)⟩]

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
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppmmpStage0
