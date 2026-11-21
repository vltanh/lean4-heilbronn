module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmmmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(698637/1000000)), ((21139/200000),(201211/500000)), ((558867/1000000),(881577/1000000)), ((92671/125000),(907/1000)), ((44037/250000),(772169/1000000)), ((92671/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((243887/500000),(432951/500000)), ((250477/1000000),(332623/500000)), ((45733/200000),(318477/500000)), ((425393/1000000),(177147/200000)), ((719699/1000000),(1)), ((119863/1000000),(59767/250000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(121429263579/200000000000)⟩, ⟨areaIndex (3,5,9),false,(813204993/1000000000)⟩, ⟨areaIndex (2,3,8),false,(139416515981/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(948025369/1000000000)⟩, ⟨areaIndex (2,3,4),false,(788259133/1000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,4),false,(105259175037/125000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(38533006863/50000000000)⟩, ⟨areaIndex (0,1,3),false,(391243427593/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(92671/125000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(141727261561/500000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(92671/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(93440326967/200000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(7422118839/40000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (121429263579/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (813204993/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (139416515981/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (948025369/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (788259133/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (105259175037/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (38533006863/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (391243427593/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (92671/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (141727261561/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (92671/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (93440326967/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (7422118839/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 1 2 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 3 5 7 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 1 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 8 9 2 3 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (1,2,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,5,7,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (3,7,8,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (3,8,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 1 3 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 19, 13],⟨areaIndex (3,5,7),false,(125441/200000)⟩⟩, .regular ⟨.polynomial 1,[51, 40, 49, 43, 12],⟨areaIndex (1,2,5),true,(15159/125000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 31, 34, 32, 6],⟨areaIndex (2,5,7),true,(1881/15625)⟩⟩, .regular ⟨.polynomial 3,[52, 21, 48, 40, 12],⟨areaIndex (1,3,8),true,(24683/250000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 25, 35, 27, 7],⟨areaIndex (3,7,9),true,(95449/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 19, 2, 27, 4],⟨areaIndex (2,5,8),true,(127777/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 19, 27, 20, 5],⟨areaIndex (5,8,9),true,(116693/1000000)⟩⟩, .regular ⟨.polynomial 7,[47, 28, 42, 38, 12],⟨areaIndex (2,5,9),true,(64567/500000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 53, 36, 57, 44, 55, 18],⟨areaIndex (1,2,8),true,(2811/25000)⟩⟩, .regular ⟨.polynomial 9,[23, 40, 21, 42, 2, 41, 11],⟨areaIndex (5,7,9),true,(31721/250000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 0, 49, 37, 8, 5, 13],⟨areaIndex (1,7,9),true,(61139/500000)⟩⟩, .regular ⟨.polynomial 11,[44, 23, 34, 37, 43, 4, 11],⟨areaIndex (2,5,7),true,(174169/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(174169/1000000)⟩, ⟨areaIndex (1,7,9),true,(61139/500000)⟩, ⟨areaIndex (5,7,9),true,(31721/250000)⟩,
   ⟨areaIndex (1,2,8),true,(2811/25000)⟩, ⟨areaIndex (2,5,9),true,(64567/500000)⟩, ⟨areaIndex (5,8,9),true,(116693/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(127777/1000000)⟩, ⟨areaIndex (3,7,9),true,(95449/1000000)⟩, ⟨areaIndex (1,3,8),true,(24683/250000)⟩,
   ⟨areaIndex (2,5,7),true,(1881/15625)⟩, ⟨areaIndex (1,2,5),true,(15159/125000)⟩, ⟨areaIndex (3,5,7),false,(125441/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 48, 40],⟨areaIndex (1,2,4),true,(7461/25000)⟩⟩, .regular ⟨.polynomial 13,[41, 7, 29],⟨areaIndex (2,4,5),true,(313777/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 9, 4],⟨areaIndex (3,5,7),false,(73859/125000)⟩⟩, .regular ⟨.polynomial 15,[35, 10, 27],⟨areaIndex (3,8,9),true,(281449/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 16,[38],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[60],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 18,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 19,[54],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (2,3,4),false,(686223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[32, 46, 65, 67, 72, 64, 9],⟨areaIndex (1,2,8),true,(140237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[30, 51, 59, 0, 31, 1],⟨areaIndex (2,3,8),false,(60941/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(60941/100000)⟩, ⟨areaIndex (1,2,8),true,(140237/1000000)⟩, ⟨areaIndex (2,3,4),false,(686223/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,8,9),true,(281449/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(73859/125000)⟩, ⟨areaIndex (2,4,5),true,(313777/1000000)⟩, ⟨areaIndex (1,2,4),true,(7461/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[30, 48, 60, 20, 72, 70, 68],⟨areaIndex (0,5,8),true,(56771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[5, 48, 13, 57, 5],⟨areaIndex (2,5,7),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[6, 49, 14, 58, 57, 47],⟨areaIndex (3,7,9),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[7, 50, 15, 59, 6, 9],⟨areaIndex (4,5,7),false,(136091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 42, 48, 50, 61, 16],⟨areaIndex (2,5,8),true,(1441/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[14, 43, 49, 51, 50, 19],⟨areaIndex (5,8,9),true,(64601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[13, 20, 3, 53, 72, 11, 70],⟨areaIndex (1,2,7),true,(146557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[14, 1, 15, 53, 14],⟨areaIndex (3,8,9),false,(112987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 44, 5, 52, 65, 3, 24],⟨areaIndex (2,5,7),true,(232563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[1, 45, 6, 53, 54, 3],⟨areaIndex (5,7,9),true,(137063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 48, 49, 50, 21, 15, 3],⟨areaIndex (1,2,8),true,(195131/1000000)⟩⟩, .regular ⟨.polynomial 20,[80, 10, 57],⟨areaIndex (0,3,5),true,(149771/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(149771/500000)⟩, ⟨areaIndex (1,2,8),true,(195131/1000000)⟩, ⟨areaIndex (5,7,9),true,(137063/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(232563/1000000)⟩, ⟨areaIndex (3,8,9),false,(112987/200000)⟩, ⟨areaIndex (1,2,7),true,(146557/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(64601/500000)⟩, ⟨areaIndex (2,5,8),true,(1441/10000)⟩, ⟨areaIndex (4,5,7),false,(136091/250000)⟩,
   ⟨areaIndex (3,7,9),true,(99767/1000000)⟩, ⟨areaIndex (2,5,7),false,(107/200)⟩, ⟨areaIndex (0,5,8),true,(56771/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[5, 74, 68],⟨areaIndex (1,2,3),true,(332557/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 73, 65],⟨areaIndex (1,2,4),true,(381131/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[76, 27, 11],⟨areaIndex (1,3,9),true,(63009/200000)⟩⟩, .regular ⟨.polynomial 0,[22, 12, 5],⟨areaIndex (3,5,7),false,(550307/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[60, 13, 52],⟨areaIndex (3,8,9),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 72, 81, 74, 49],⟨areaIndex (2,5,9),true,(27347/200000)⟩⟩,
   .regular ⟨.polynomial 3,[91, 1, 87, 3, 51],⟨areaIndex (1,3,8),true,(52293/500000)⟩⟩, .regular ⟨.polynomial 5,[76, 57, 10, 65, 3],⟨areaIndex (2,5,8),true,(164591/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 10, 65, 58, 4],⟨areaIndex (5,8,9),true,(70223/500000)⟩⟩, .regular ⟨.polynomial 26,[77, 62, 74, 68, 19],⟨areaIndex (3,4,7),true,(48499/500000)⟩⟩,
   .regular ⟨.polynomial 9,[60, 77, 58, 79, 1, 78, 22],⟨areaIndex (5,7,9),true,(148763/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 0, 86, 74, 28, 20, 27],⟨areaIndex (1,7,9),true,(129/800)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(129/800)⟩, ⟨areaIndex (5,7,9),true,(148763/1000000)⟩, ⟨areaIndex (3,4,7),true,(48499/500000)⟩,
   ⟨areaIndex (5,8,9),true,(70223/500000)⟩, ⟨areaIndex (2,5,8),true,(164591/1000000)⟩, ⟨areaIndex (1,3,8),true,(52293/500000)⟩,
   ⟨areaIndex (2,5,9),true,(27347/200000)⟩, ⟨areaIndex (3,8,9),true,(285767/1000000)⟩, ⟨areaIndex (3,5,7),false,(550307/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(63009/200000)⟩, ⟨areaIndex (1,2,4),true,(381131/1000000)⟩, ⟨areaIndex (1,2,3),true,(332557/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[86, 0, 21],⟨areaIndex (1,3,9),true,(354017/1000000)⟩⟩, .regular ⟨.polynomial 28,[81, 78, 3],⟨areaIndex (2,3,4),true,(141499/500000)⟩⟩,
   .regular ⟨.polynomial 13,[78, 6, 66],⟨areaIndex (2,4,5),true,(350591/1000000)⟩⟩, .regular ⟨.polynomial 14,[34, 24, 4],⟨areaIndex (3,5,7),false,(538607/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15],⟨areaIndex (1,2,5),true,(332557/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (2,4,5),false,(358501/500000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(649409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[62, 83, 91, 20, 63, 0],⟨areaIndex (2,3,8),false,(599601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[62, 80, 92, 13, 104, 20, 100],⟨areaIndex (0,5,8),true,(11581/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[37, 80, 24, 89, 3, 39],⟨areaIndex (4,5,7),false,(253683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 72, 78, 80, 91, 25],⟨areaIndex (2,5,8),true,(84083/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[7, 73, 79, 81, 80, 12],⟨areaIndex (5,8,9),true,(145517/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(145517/1000000)⟩, ⟨areaIndex (2,5,8),true,(84083/500000)⟩, ⟨areaIndex (4,5,7),false,(253683/500000)⟩,
   ⟨areaIndex (0,5,8),true,(11581/100000)⟩, ⟨areaIndex (2,3,8),false,(599601/1000000)⟩, ⟨areaIndex (2,3,4),false,(649409/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(358501/500000)⟩, ⟨areaIndex (1,2,5),true,(332557/1000000)⟩, ⟨areaIndex (3,5,7),false,(538607/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(350591/1000000)⟩, ⟨areaIndex (2,3,4),true,(141499/500000)⟩, ⟨areaIndex (1,3,9),true,(354017/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[43, 13, 33, 83, 23, 7, 100],⟨areaIndex (1,2,7),true,(168637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[44, 1, 20, 83, 44],⟨areaIndex (3,8,9),false,(27431/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 74, 35, 82, 95, 3, 20],⟨areaIndex (2,5,7),true,(48989/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 77, 78, 79, 25, 10, 2],⟨areaIndex (1,2,8),true,(237633/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[109, 7, 86],⟨areaIndex (0,3,5),true,(30181/100000)⟩⟩, .regular ⟨.polynomial 21,[4, 103, 97],⟨areaIndex (1,2,3),true,(354637/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 102, 94],⟨areaIndex (1,2,4),true,(423633/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 98, 107, 100, 75],⟨areaIndex (2,5,9),true,(17989/125000)⟩⟩,
   .regular ⟨.polynomial 3,[117, 27, 113, 19, 77],⟨areaIndex (1,3,8),true,(109191/1000000)⟩⟩, .regular ⟨.polynomial 5,[102, 83, 6, 91, 17],⟨areaIndex (2,5,8),true,(2661/15625)⟩⟩,
   .regular ⟨.polynomial 9,[84, 101, 82, 103, 10, 102, 14],⟨areaIndex (5,7,9),true,(151983/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 0, 110, 98, 18, 44, 51],⟨areaIndex (1,7,9),true,(86011/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(86011/500000)⟩, ⟨areaIndex (5,7,9),true,(151983/1000000)⟩, ⟨areaIndex (2,5,8),true,(2661/15625)⟩,
   ⟨areaIndex (1,3,8),true,(109191/1000000)⟩, ⟨areaIndex (2,5,9),true,(17989/125000)⟩, ⟨areaIndex (1,2,4),true,(423633/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(354637/1000000)⟩, ⟨areaIndex (0,3,5),true,(30181/100000)⟩, ⟨areaIndex (1,2,8),true,(237633/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(48989/200000)⟩, ⟨areaIndex (3,8,9),false,(27431/50000)⟩, ⟨areaIndex (1,2,7),true,(168637/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 27,[110, 0, 45],⟨areaIndex (1,3,9),true,(364789/1000000)⟩⟩, .regular ⟨.polynomial 13,[101, 3, 89],⟨areaIndex (2,4,5),true,(22269/62500)⟩⟩,
   .regular ⟨.polynomial 14,[57, 47, 3],⟨areaIndex (3,5,7),false,(535387/1000000)⟩⟩, .regular ⟨.polynomial 17,[9],⟨areaIndex (1,2,5),true,(354637/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(40231/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[84, 105, 113, 13, 85, 0],⟨areaIndex (2,3,8),false,(37213/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[84, 102, 114, 9, 126, 13, 122],⟨areaIndex (0,5,8),true,(116061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[59, 102, 16, 111, 25, 61],⟨areaIndex (4,5,7),false,(250059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 94, 100, 102, 113, 17],⟨areaIndex (2,5,8),true,(2677/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 95, 101, 103, 102, 10],⟨areaIndex (5,8,9),true,(18369/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[65, 11, 55, 105, 16, 6, 122],⟨areaIndex (1,2,7),true,(176679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[66, 1, 42, 105, 66],⟨areaIndex (3,8,9),false,(109437/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(109437/200000)⟩, ⟨areaIndex (1,2,7),true,(176679/1000000)⟩, ⟨areaIndex (5,8,9),true,(18369/125000)⟩,
   ⟨areaIndex (2,5,8),true,(2677/15625)⟩, ⟨areaIndex (4,5,7),false,(250059/500000)⟩, ⟨areaIndex (0,5,8),true,(116061/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(37213/62500)⟩, ⟨areaIndex (2,3,4),false,(40231/62500)⟩, ⟨areaIndex (1,2,5),true,(354637/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(535387/1000000)⟩, ⟨areaIndex (2,4,5),true,(22269/62500)⟩, ⟨areaIndex (1,3,9),true,(364789/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 96, 57, 104, 117, 3, 16],⟨areaIndex (2,5,7),true,(125227/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 99, 100, 101, 18, 9, 2],⟨areaIndex (1,2,8),true,(255693/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[131, 7, 108],⟨areaIndex (0,3,5),true,(302061/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 125, 119],⟨areaIndex (1,2,3),true,(362679/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 124, 116],⟨areaIndex (1,2,4),true,(441693/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 120, 129, 122, 97],⟨areaIndex (2,5,9),true,(14687/100000)⟩⟩,
   .regular ⟨.polynomial 3,[139, 49, 135, 17, 99],⟨areaIndex (1,3,8),true,(110463/1000000)⟩⟩, .regular ⟨.polynomial 5,[124, 105, 6, 113, 16],⟨areaIndex (2,5,8),true,(34457/200000)⟩⟩,
   .regular ⟨.polynomial 9,[106, 123, 104, 125, 10, 124, 14],⟨areaIndex (5,7,9),true,(153277/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 0, 132, 120, 17, 66, 73],⟨areaIndex (1,7,9),true,(44079/250000)⟩⟩,
   .regular ⟨.polynomial 27,[132, 0, 67],⟨areaIndex (1,3,9),true,(369083/1000000)⟩⟩, .regular ⟨.polynomial 13,[123, 3, 111],⟨areaIndex (2,4,5),true,(71657/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(71657/200000)⟩, ⟨areaIndex (1,3,9),true,(369083/1000000)⟩, ⟨areaIndex (1,7,9),true,(44079/250000)⟩,
   ⟨areaIndex (5,7,9),true,(153277/1000000)⟩, ⟨areaIndex (2,5,8),true,(34457/200000)⟩, ⟨areaIndex (1,3,8),true,(110463/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(14687/100000)⟩, ⟨areaIndex (1,2,4),true,(441693/1000000)⟩, ⟨areaIndex (1,2,3),true,(362679/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(302061/1000000)⟩, ⟨areaIndex (1,2,8),true,(255693/1000000)⟩, ⟨areaIndex (2,5,7),true,(125227/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 14,[79, 69, 3],⟨areaIndex (3,5,7),false,(534093/1000000)⟩⟩, .regular ⟨.polynomial 17,[9],⟨areaIndex (1,2,5),true,(362679/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(128343/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[106, 127, 135, 13, 107, 0],⟨areaIndex (2,3,8),false,(118717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[106, 124, 136, 9, 148, 13, 144],⟨areaIndex (0,5,8),true,(116089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[81, 124, 16, 133, 47, 83],⟨areaIndex (4,5,7),false,(248447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 116, 122, 124, 135, 17],⟨areaIndex (2,5,8),true,(86351/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 117, 123, 125, 124, 10],⟨areaIndex (5,8,9),true,(147533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[87, 11, 77, 127, 16, 6, 144],⟨areaIndex (1,2,7),true,(89847/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[88, 1, 64, 127, 88],⟨areaIndex (3,8,9),false,(136651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 118, 79, 126, 139, 3, 16],⟨areaIndex (2,5,7),true,(252733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 121, 122, 123, 18, 9, 2],⟨areaIndex (1,2,8),true,(131489/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(131489/500000)⟩, ⟨areaIndex (2,5,7),true,(252733/1000000)⟩, ⟨areaIndex (3,8,9),false,(136651/250000)⟩,
   ⟨areaIndex (1,2,7),true,(89847/500000)⟩, ⟨areaIndex (5,8,9),true,(147533/1000000)⟩, ⟨areaIndex (2,5,8),true,(86351/500000)⟩,
   ⟨areaIndex (4,5,7),false,(248447/500000)⟩, ⟨areaIndex (0,5,8),true,(116089/1000000)⟩, ⟨areaIndex (2,3,8),false,(118717/200000)⟩,
   ⟨areaIndex (2,3,4),false,(128343/200000)⟩, ⟨areaIndex (1,2,5),true,(362679/1000000)⟩, ⟨areaIndex (3,5,7),false,(534093/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[153, 7, 130],⟨areaIndex (0,3,5),true,(302089/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 147, 141],⟨areaIndex (1,2,3),true,(182847/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 146, 138],⟨areaIndex (1,2,4),true,(224489/500000)⟩⟩, .regular ⟨.polynomial 25,[13, 142, 151, 144, 119],⟨areaIndex (2,5,9),true,(36987/250000)⟩⟩,
   .regular ⟨.polynomial 3,[161, 71, 157, 17, 121],⟨areaIndex (1,3,8),true,(110971/1000000)⟩⟩, .regular ⟨.polynomial 5,[146, 127, 6, 135, 16],⟨areaIndex (2,5,8),true,(173099/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[128, 145, 126, 147, 10, 146, 14],⟨areaIndex (5,7,9),true,(153839/1000000)⟩⟩, .regular ⟨.polynomial 13,[143, 1, 131],⟨areaIndex (2,4,5),true,(359099/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[99, 89, 1],⟨areaIndex (3,5,7),false,(533531/1000000)⟩⟩, .regular ⟨.polynomial 17,[7],⟨areaIndex (1,2,5),true,(182847/500000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(640901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[126, 147, 155, 11, 127, 0],⟨areaIndex (2,3,8),false,(296409/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(296409/500000)⟩, ⟨areaIndex (2,3,4),false,(640901/1000000)⟩, ⟨areaIndex (1,2,5),true,(182847/500000)⟩,
   ⟨areaIndex (3,5,7),false,(533531/1000000)⟩, ⟨areaIndex (2,4,5),true,(359099/1000000)⟩, ⟨areaIndex (5,7,9),true,(153839/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(173099/1000000)⟩, ⟨areaIndex (1,3,8),true,(110971/1000000)⟩, ⟨areaIndex (2,5,9),true,(36987/250000)⟩,
   ⟨areaIndex (1,2,4),true,(224489/500000)⟩, ⟨areaIndex (1,2,3),true,(182847/500000)⟩, ⟨areaIndex (0,3,5),true,(302089/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[126, 144, 156, 7, 168, 11, 164],⟨areaIndex (0,5,8),true,(29023/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[101, 144, 14, 153, 67, 103],⟨areaIndex (4,5,7),false,(12389/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 136, 142, 144, 155, 15],⟨areaIndex (2,5,8),true,(86641/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 137, 143, 145, 144, 8],⟨areaIndex (5,8,9),true,(147787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[107, 9, 97, 147, 14, 6, 164],⟨areaIndex (1,2,7),true,(90429/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[108, 1, 84, 147, 108],⟨areaIndex (3,8,9),false,(10927/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 138, 99, 146, 159, 3, 14],⟨areaIndex (2,5,7),true,(126793/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 141, 142, 143, 16, 9, 2],⟨areaIndex (1,2,8),true,(132931/500000)⟩⟩,
   .regular ⟨.polynomial 20,[173, 7, 150],⟨areaIndex (0,3,5),true,(75523/250000)⟩⟩, .regular ⟨.polynomial 21,[4, 167, 161],⟨areaIndex (1,2,3),true,(183429/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 166, 158],⟨areaIndex (1,2,4),true,(225931/500000)⟩⟩, .regular ⟨.polynomial 25,[13, 162, 171, 164, 139],⟨areaIndex (2,5,9),true,(2318/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(2318/15625)⟩, ⟨areaIndex (1,2,4),true,(225931/500000)⟩, ⟨areaIndex (1,2,3),true,(183429/500000)⟩,
   ⟨areaIndex (0,3,5),true,(75523/250000)⟩, ⟨areaIndex (1,2,8),true,(132931/500000)⟩, ⟨areaIndex (2,5,7),true,(126793/500000)⟩,
   ⟨areaIndex (3,8,9),false,(10927/20000)⟩, ⟨areaIndex (1,2,7),true,(90429/500000)⟩, ⟨areaIndex (5,8,9),true,(147787/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(86641/500000)⟩, ⟨areaIndex (4,5,7),false,(12389/25000)⟩, ⟨areaIndex (0,5,8),true,(29023/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[165, 146, 5, 154, 15],⟨areaIndex (2,5,8),true,(17343/100000)⟩⟩, .regular ⟨.polynomial 9,[147, 164, 145, 166, 9, 165, 13],⟨areaIndex (5,7,9),true,(77039/500000)⟩⟩,
   .regular ⟨.polynomial 13,[162, 1, 150],⟨areaIndex (2,4,5),true,(35943/100000)⟩⟩, .regular ⟨.polynomial 14,[118, 108, 1],⟨areaIndex (3,5,7),false,(133323/250000)⟩⟩,
   .regular ⟨.polynomial 17,[6],⟨areaIndex (1,2,5),true,(183429/500000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(64057/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[145, 166, 174, 10, 146, 0],⟨areaIndex (2,3,8),false,(592507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[119, 162, 12, 171, 85, 121],⟨areaIndex (4,5,7),false,(495061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 154, 160, 162, 173, 13],⟨areaIndex (2,5,8),true,(43377/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 155, 161, 163, 162, 7],⟨areaIndex (5,8,9),true,(29579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[125, 8, 115, 165, 12, 5, 182],⟨areaIndex (1,2,7),true,(45329/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[126, 1, 102, 165, 126],⟨areaIndex (3,8,9),false,(273121/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(273121/500000)⟩, ⟨areaIndex (1,2,7),true,(45329/250000)⟩, ⟨areaIndex (5,8,9),true,(29579/200000)⟩,
   ⟨areaIndex (2,5,8),true,(43377/250000)⟩, ⟨areaIndex (4,5,7),false,(495061/1000000)⟩, ⟨areaIndex (2,3,8),false,(592507/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(64057/100000)⟩, ⟨areaIndex (1,2,5),true,(183429/500000)⟩, ⟨areaIndex (3,5,7),false,(133323/250000)⟩,
   ⟨areaIndex (2,4,5),true,(35943/100000)⟩, ⟨areaIndex (5,7,9),true,(77039/500000)⟩, ⟨areaIndex (2,5,8),true,(17343/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 156, 117, 164, 177, 3, 12],⟨areaIndex (2,5,7),true,(25391/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 159, 160, 161, 14, 8, 2],⟨areaIndex (1,2,8),true,(133497/500000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 184, 178],⟨areaIndex (1,2,3),true,(91829/250000)⟩⟩, .regular ⟨.polynomial 22,[1, 183, 175],⟨areaIndex (1,2,4),true,(226497/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 179, 188, 181, 156],⟨areaIndex (2,5,9),true,(37127/250000)⟩⟩, .regular ⟨.polynomial 5,[182, 163, 4, 171, 13],⟨areaIndex (2,5,8),true,(34713/200000)⟩⟩,
   .regular ⟨.polynomial 9,[164, 181, 162, 183, 8, 182, 11],⟨areaIndex (5,7,9),true,(2409/15625)⟩⟩, .regular ⟨.polynomial 13,[179, 1, 167],⟨areaIndex (2,4,5),true,(71913/200000)⟩⟩,
   .regular ⟨.polynomial 14,[135, 125, 1],⟨areaIndex (3,5,7),false,(266597/500000)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (1,2,5),true,(91829/250000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(128087/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[162, 183, 191, 9, 163, 0],⟨areaIndex (2,3,8),false,(592383/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(592383/1000000)⟩, ⟨areaIndex (2,3,4),false,(128087/200000)⟩, ⟨areaIndex (1,2,5),true,(91829/250000)⟩,
   ⟨areaIndex (3,5,7),false,(266597/500000)⟩, ⟨areaIndex (2,4,5),true,(71913/200000)⟩, ⟨areaIndex (5,7,9),true,(2409/15625)⟩,
   ⟨areaIndex (2,5,8),true,(34713/200000)⟩, ⟨areaIndex (2,5,9),true,(37127/250000)⟩, ⟨areaIndex (1,2,4),true,(226497/500000)⟩,
   ⟨areaIndex (1,2,3),true,(91829/250000)⟩, ⟨areaIndex (1,2,8),true,(133497/500000)⟩, ⟨areaIndex (2,5,7),true,(25391/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[136, 179, 11, 188, 102, 138],⟨areaIndex (4,5,7),false,(494871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 171, 177, 179, 190, 12],⟨areaIndex (2,5,8),true,(43399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 172, 178, 180, 179, 7],⟨areaIndex (5,8,9),true,(147939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[142, 8, 132, 182, 12, 5, 199],⟨areaIndex (1,2,7),true,(90749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[143, 1, 119, 182, 143],⟨areaIndex (3,8,9),false,(273099/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 173, 134, 181, 194, 3, 12],⟨areaIndex (2,5,7),true,(50807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 176, 177, 178, 14, 8, 2],⟨areaIndex (1,2,8),true,(267439/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 201, 195],⟨areaIndex (1,2,3),true,(183749/500000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 200, 192],⟨areaIndex (1,2,4),true,(453439/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 196, 205, 198, 173],⟨areaIndex (2,5,9),true,(14857/100000)⟩⟩,
   .regular ⟨.polynomial 5,[199, 180, 4, 188, 13],⟨areaIndex (2,5,8),true,(86809/500000)⟩⟩, .regular ⟨.polynomial 9,[181, 198, 179, 200, 8, 199, 11],⟨areaIndex (5,7,9),true,(30843/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(30843/200000)⟩, ⟨areaIndex (2,5,8),true,(86809/500000)⟩, ⟨areaIndex (2,5,9),true,(14857/100000)⟩,
   ⟨areaIndex (1,2,4),true,(453439/1000000)⟩, ⟨areaIndex (1,2,3),true,(183749/500000)⟩, ⟨areaIndex (1,2,8),true,(267439/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(50807/200000)⟩, ⟨areaIndex (3,8,9),false,(273099/500000)⟩, ⟨areaIndex (1,2,7),true,(90749/500000)⟩,
   ⟨areaIndex (5,8,9),true,(147939/1000000)⟩, ⟨areaIndex (2,5,8),true,(43399/250000)⟩, ⟨areaIndex (4,5,7),false,(494871/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[196, 1, 184],⟨areaIndex (2,4,5),true,(179809/500000)⟩⟩, .regular ⟨.polynomial 14,[152, 142, 1],⟨areaIndex (3,5,7),false,(106631/200000)⟩⟩,
   .regular ⟨.polynomial 17,[6],⟨areaIndex (1,2,5),true,(183749/500000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(320191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[179, 200, 208, 9, 180, 0],⟨areaIndex (2,3,8),false,(296167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[153, 196, 11, 205, 119, 155],⟨areaIndex (4,5,7),false,(247399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 188, 194, 196, 207, 12],⟨areaIndex (2,5,8),true,(173631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 189, 195, 197, 196, 7],⟨areaIndex (5,8,9),true,(36989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[159, 8, 149, 199, 12, 5, 216],⟨areaIndex (1,2,7),true,(181571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[160, 1, 136, 199, 160],⟨areaIndex (3,8,9),false,(546181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 190, 151, 198, 211, 3, 12],⟨areaIndex (2,5,7),true,(50817/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 193, 194, 195, 14, 8, 2],⟨areaIndex (1,2,8),true,(8363/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(8363/31250)⟩, ⟨areaIndex (2,5,7),true,(50817/200000)⟩, ⟨areaIndex (3,8,9),false,(546181/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(181571/1000000)⟩, ⟨areaIndex (5,8,9),true,(36989/250000)⟩, ⟨areaIndex (2,5,8),true,(173631/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(247399/500000)⟩, ⟨areaIndex (2,3,8),false,(296167/500000)⟩, ⟨areaIndex (2,3,4),false,(320191/500000)⟩,
   ⟨areaIndex (1,2,5),true,(183749/500000)⟩, ⟨areaIndex (3,5,7),false,(106631/200000)⟩, ⟨areaIndex (2,4,5),true,(179809/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 21,[3, 218, 212],⟨areaIndex (1,2,3),true,(367571/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 217, 209],⟨areaIndex (1,2,4),true,(28351/62500)⟩⟩,
   .regular ⟨.polynomial 25,[11, 213, 222, 215, 190],⟨areaIndex (2,5,9),true,(74297/500000)⟩⟩, .regular ⟨.polynomial 5,[216, 197, 4, 205, 13],⟨areaIndex (2,5,8),true,(4341/25000)⟩⟩,
   .regular ⟨.polynomial 9,[198, 215, 196, 217, 8, 216, 11],⟨areaIndex (5,7,9),true,(15423/100000)⟩⟩, .regular ⟨.polynomial 10,[4, 0, 224, 212, 14, 158, 165],⟨areaIndex (1,7,9),true,(178943/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[224, 0, 159],⟨areaIndex (1,3,9),true,(37171/100000)⟩⟩, .regular ⟨.polynomial 13,[215, 3, 203],⟨areaIndex (2,4,5),true,(8991/25000)⟩⟩,
   .regular ⟨.polynomial 14,[171, 161, 3],⟨areaIndex (3,5,7),false,(26657/50000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (1,2,5),true,(367571/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(16009/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[198, 219, 227, 11, 199, 0],⟨areaIndex (2,3,8),false,(296157/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(296157/500000)⟩, ⟨areaIndex (2,3,4),false,(16009/25000)⟩, ⟨areaIndex (1,2,5),true,(367571/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(26657/50000)⟩, ⟨areaIndex (2,4,5),true,(8991/25000)⟩, ⟨areaIndex (1,3,9),true,(37171/100000)⟩,
   ⟨areaIndex (1,7,9),true,(178943/1000000)⟩, ⟨areaIndex (5,7,9),true,(15423/100000)⟩, ⟨areaIndex (2,5,8),true,(4341/25000)⟩,
   ⟨areaIndex (2,5,9),true,(74297/500000)⟩, ⟨areaIndex (1,2,4),true,(28351/62500)⟩, ⟨areaIndex (1,2,3),true,(367571/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[172, 215, 13, 224, 138, 174],⟨areaIndex (4,5,7),false,(494769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 207, 213, 215, 226, 14],⟨areaIndex (2,5,8),true,(34729/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 208, 214, 216, 215, 9],⟨areaIndex (5,8,9),true,(147963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[178, 10, 168, 218, 14, 5, 235],⟨areaIndex (1,2,7),true,(181599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[179, 1, 155, 218, 179],⟨areaIndex (3,8,9),false,(273087/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 209, 170, 217, 230, 3, 14],⟨areaIndex (2,5,7),true,(31763/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 212, 213, 214, 16, 8, 2],⟨areaIndex (1,2,8),true,(53537/200000)⟩⟩, .regular ⟨.polynomial 21,[3, 237, 231],⟨areaIndex (1,2,3),true,(367599/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 236, 228],⟨areaIndex (1,2,4),true,(90737/200000)⟩⟩, .regular ⟨.polynomial 25,[11, 232, 241, 234, 209],⟨areaIndex (2,5,9),true,(37151/250000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 223, 241, 0, 182],⟨areaIndex (1,5,9),true,(402717/1000000)⟩⟩, .regular ⟨.polynomial 5,[236, 217, 5, 225, 14],⟨areaIndex (2,5,8),true,(10853/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(10853/62500)⟩, ⟨areaIndex (1,5,9),true,(402717/1000000)⟩, ⟨areaIndex (2,5,9),true,(37151/250000)⟩,
   ⟨areaIndex (1,2,4),true,(90737/200000)⟩, ⟨areaIndex (1,2,3),true,(367599/1000000)⟩, ⟨areaIndex (1,2,8),true,(53537/200000)⟩,
   ⟨areaIndex (2,5,7),true,(31763/125000)⟩, ⟨areaIndex (3,8,9),false,(273087/500000)⟩, ⟨areaIndex (1,2,7),true,(181599/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(147963/1000000)⟩, ⟨areaIndex (2,5,8),true,(34729/200000)⟩, ⟨areaIndex (4,5,7),false,(494769/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 9,[218, 235, 216, 237, 9, 236, 12],⟨areaIndex (5,7,9),true,(154237/1000000)⟩⟩, .regular ⟨.polynomial 30,[244, 217, 2, 225, 18, 219, 188],⟨areaIndex (1,7,8),true,(17909/100000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 1, 245, 233, 16, 179, 186],⟨areaIndex (1,7,9),true,(178959/1000000)⟩⟩, .regular ⟨.polynomial 31,[243, 1, 222],⟨areaIndex (1,4,7),true,(36509/100000)⟩⟩,
   .regular ⟨.polynomial 13,[236, 4, 224],⟨areaIndex (2,4,5),true,(11239/31250)⟩⟩, .regular ⟨.polynomial 14,[192, 182, 4],⟨areaIndex (3,5,7),false,(533133/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,4),false,(20011/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[191, 234, 13, 243, 157, 193],⟨areaIndex (4,5,7),false,(247379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[0, 226, 227, 228, 237, 2],⟨areaIndex (3,5,8),false,(12609/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(12609/40000)⟩, ⟨areaIndex (4,5,7),false,(247379/500000)⟩, ⟨areaIndex (2,3,4),false,(20011/31250)⟩,
   ⟨areaIndex (3,5,7),false,(533133/1000000)⟩, ⟨areaIndex (2,4,5),true,(11239/31250)⟩, ⟨areaIndex (1,4,7),true,(36509/100000)⟩,
   ⟨areaIndex (1,7,9),true,(178959/1000000)⟩, ⟨areaIndex (1,7,8),true,(17909/100000)⟩, ⟨areaIndex (5,7,9),true,(154237/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(75523/250000)⟩, ⟨areaIndex (1,2,4),true,(90737/200000)⟩, ⟨areaIndex (1,4,7),true,(36509/100000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(178959/1000000)⟩, ⟨areaIndex (2,3,4),true,(141499/500000)⟩,
   ⟨areaIndex (2,3,4),false,(20011/31250)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(12609/40000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppmStage1
