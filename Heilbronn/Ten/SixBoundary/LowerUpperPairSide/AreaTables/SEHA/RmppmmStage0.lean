module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (881585595239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (84136739043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 8 1 2 3 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 8 2 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 7 2 3 4 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 4 8 0 2 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def terms10 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms15 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,2,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,5) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (1,2,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,5,7) 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (2,5,7) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 5 0 3 4 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,5,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,8,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 0 3 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   clause10_holds S hbox hs,
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 22, 13],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[50, 24, 44, 33, 9],⟨areaIndex (1,2,5),true,(102643/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 24, 30, 25, 6],⟨areaIndex (3,5,7),true,(74687/500000)⟩⟩, .regular ⟨.polynomial 3,[50, 26, 43, 1, 6],⟨areaIndex (0,2,5),true,(11763/125000)⟩⟩,
   .regular ⟨.polynomial 4,[27, 14, 21, 1, 3],⟨areaIndex (3,5,8),true,(100633/1000000)⟩⟩, .regular ⟨.polynomial 5,[37, 39, 28, 50, 3, 43, 8],⟨areaIndex (0,2,8),true,(101027/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 40, 22, 0, 29, 41, 6],⟨areaIndex (0,3,8),true,(56651/500000)⟩⟩, .regular ⟨.polynomial 7,[31, 33, 23, 38, 27, 35, 9],⟨areaIndex (1,4,7),true,(58233/500000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 19, 31, 43, 4, 22, 15],⟨areaIndex (2,4,8),true,(22551/200000)⟩⟩, .regular ⟨.polynomial 9,[0, 26, 20],⟨areaIndex (2,4,5),true,(59751/200000)⟩⟩,
   .regular ⟨.polynomial 10,[26],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 11,[43],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,5),true,(59751/200000)⟩,
   ⟨areaIndex (2,4,8),true,(22551/200000)⟩, ⟨areaIndex (1,4,7),true,(58233/500000)⟩, ⟨areaIndex (0,3,8),true,(56651/500000)⟩,
   ⟨areaIndex (0,2,8),true,(101027/1000000)⟩, ⟨areaIndex (3,5,8),true,(100633/1000000)⟩, ⟨areaIndex (0,2,5),true,(11763/125000)⟩,
   ⟨areaIndex (3,5,7),true,(74687/500000)⟩, ⟨areaIndex (1,2,5),true,(102643/1000000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 13,[29],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 14,[38],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[22, 10, 49, 8, 64, 47, 3],⟨areaIndex (1,2,8),true,(136597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[22, 28, 49, 55, 65, 48, 46],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[22, 28, 51, 52, 63, 9, 43],⟨areaIndex (1,7,8),true,(59053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[23, 29, 52, 53, 62, 42, 41],⟨areaIndex (2,3,8),true,(328741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[24, 30, 53, 54, 61, 38, 37],⟨areaIndex (2,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[25, 31, 54, 55, 59, 35, 17],⟨areaIndex (3,7,8),true,(24939/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[25, 43, 49, 4, 9, 7],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 19, 40, 44, 71, 70, 69],⟨areaIndex (0,1,7),true,(11089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 18, 40, 4, 72, 71, 70],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,1,7),true,(11089/100000)⟩, ⟨areaIndex (2,5,7),false,(313263/500000)⟩,
   ⟨areaIndex (3,7,8),true,(24939/250000)⟩, ⟨areaIndex (2,7,8),true,(115293/1000000)⟩, ⟨areaIndex (2,3,8),true,(328741/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(59053/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (1,2,8),true,(136597/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[10, 19, 41, 5, 68, 11],⟨areaIndex (0,2,8),true,(12973/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[11, 20, 42, 6, 26, 14],⟨areaIndex (3,8,9),false,(673939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 36, 6, 43, 50, 42, 41],⟨areaIndex (3,4,8),true,(120609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 37, 7, 44, 50, 24],⟨areaIndex (3,5,8),true,(31297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[2, 37, 40, 7, 72, 3, 69],⟨areaIndex (0,2,7),true,(24747/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 38, 41, 8, 61, 13, 59],⟨areaIndex (1,2,7),true,(124683/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 40],⟨areaIndex (2,3,5),true,(349803/500000)⟩⟩, .regular ⟨.polynomial 16,[2, 70, 53],⟨areaIndex (0,2,3),true,(61947/200000)⟩⟩,
   .regular ⟨.polynomial 17,[25, 66, 4],⟨areaIndex (0,3,5),true,(33149/100000)⟩⟩, .regular ⟨.polynomial 18,[3, 61, 55],⟨areaIndex (1,2,3),true,(310683/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[59, 16, 44],⟨areaIndex (1,5,7),true,(152053/500000)⟩⟩, .regular ⟨.polynomial 20,[52, 15, 45],⟨areaIndex (2,5,7),true,(301293/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(301293/1000000)⟩, ⟨areaIndex (1,5,7),true,(152053/500000)⟩, ⟨areaIndex (1,2,3),true,(310683/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(33149/100000)⟩, ⟨areaIndex (0,2,3),true,(61947/200000)⟩, ⟨areaIndex (2,3,5),true,(349803/500000)⟩,
   ⟨areaIndex (1,2,7),true,(124683/1000000)⟩, ⟨areaIndex (0,2,7),true,(24747/200000)⟩, ⟨areaIndex (3,5,8),true,(31297/250000)⟩,
   ⟨areaIndex (3,4,8),true,(120609/1000000)⟩, ⟨areaIndex (3,8,9),false,(673939/1000000)⟩, ⟨areaIndex (0,2,8),true,(12973/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[4, 0, 23, 58, 22],⟨areaIndex (0,2,7),true,(131497/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 1, 25, 59, 23],⟨areaIndex (1,2,7),true,(32953/250000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 54, 5, 62, 24],⟨areaIndex (0,3,4),true,(133727/1000000)⟩⟩, .regular ⟨.polynomial 2,[68, 61, 67, 8, 43],⟨areaIndex (3,5,7),true,(1201/8000)⟩⟩,
   .regular ⟨.polynomial 7,[64, 5, 56, 2, 30, 68, 26],⟨areaIndex (1,4,7),true,(137693/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 58, 14, 28, 76, 10, 26],⟨areaIndex (0,3,8),true,(1927/12500)⟩⟩,
   .regular ⟨.polynomial 8,[10, 53, 11, 77, 29, 15, 49],⟨areaIndex (2,4,8),true,(36221/250000)⟩⟩, .regular ⟨.polynomial 25,[6, 82, 65],⟨areaIndex (0,2,3),true,(317497/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 72, 66],⟨areaIndex (1,2,3),true,(79453/250000)⟩⟩, .regular ⟨.polynomial 9,[2, 62, 56],⟨areaIndex (2,4,5),true,(82721/250000)⟩⟩,
   .regular ⟨.polynomial 11,[1],⟨areaIndex (1,2,5),true,(79453/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[52, 58, 81, 82, 24, 6, 12],⟨areaIndex (1,7,8),true,(137261/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(137261/1000000)⟩, ⟨areaIndex (1,2,5),true,(79453/250000)⟩, ⟨areaIndex (2,4,5),true,(82721/250000)⟩,
   ⟨areaIndex (1,2,3),true,(79453/250000)⟩, ⟨areaIndex (0,2,3),true,(317497/1000000)⟩, ⟨areaIndex (2,4,8),true,(36221/250000)⟩,
   ⟨areaIndex (0,3,8),true,(1927/12500)⟩, ⟨areaIndex (1,4,7),true,(137693/1000000)⟩, ⟨areaIndex (3,5,7),true,(1201/8000)⟩,
   ⟨areaIndex (0,3,4),true,(133727/1000000)⟩, ⟨areaIndex (1,2,7),true,(32953/250000)⟩, ⟨areaIndex (0,2,7),true,(131497/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[53, 59, 82, 83, 11, 67, 12],⟨areaIndex (2,7,8),true,(6129/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[54, 60, 83, 84, 88, 64, 9],⟨areaIndex (3,7,8),true,(49923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[54, 72, 78, 12, 3, 36],⟨areaIndex (2,5,7),false,(24853/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[37, 11, 15, 73, 100, 99, 98],⟨areaIndex (0,1,7),true,(112319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[38, 12, 16, 74, 8, 39],⟨areaIndex (0,2,7),true,(5363/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[39, 13, 17, 75, 8, 6],⟨areaIndex (1,2,7),true,(138159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 64, 5, 71, 7, 19],⟨areaIndex (1,5,8),true,(2909/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 65, 6, 72, 79, 71, 70],⟨areaIndex (3,4,8),true,(3021/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 66, 7, 73, 25, 16],⟨areaIndex (3,5,8),true,(127187/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 67],⟨areaIndex (2,3,5),true,(43731/62500)⟩⟩,
   .regular ⟨.polynomial 16,[5, 97, 80],⟨areaIndex (0,2,3),true,(12803/40000)⟩⟩, .regular ⟨.polynomial 17,[17, 93, 2],⟨areaIndex (0,3,5),true,(374347/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(374347/1000000)⟩, ⟨areaIndex (0,2,3),true,(12803/40000)⟩, ⟨areaIndex (2,3,5),true,(43731/62500)⟩,
   ⟨areaIndex (3,5,8),true,(127187/1000000)⟩, ⟨areaIndex (3,4,8),true,(3021/25000)⟩, ⟨areaIndex (1,5,8),true,(2909/31250)⟩,
   ⟨areaIndex (1,2,7),true,(138159/1000000)⟩, ⟨areaIndex (0,2,7),true,(5363/40000)⟩, ⟨areaIndex (0,1,7),true,(112319/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(24853/40000)⟩, ⟨areaIndex (3,7,8),true,(49923/500000)⟩, ⟨areaIndex (2,7,8),true,(6129/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[6, 88, 82],⟨areaIndex (1,2,3),true,(324159/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 13, 71],⟨areaIndex (1,5,7),true,(323349/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[79, 13, 72],⟨areaIndex (2,5,7),true,(15429/50000)⟩⟩, .regular ⟨.polynomial 21,[4, 0, 50, 85, 49],⟨areaIndex (0,2,7),true,(137503/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 1, 17, 86, 50],⟨areaIndex (1,2,7),true,(17859/125000)⟩⟩, .regular ⟨.polynomial 23,[6, 81, 5, 89, 51],⟨areaIndex (0,3,4),true,(147971/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[95, 88, 94, 8, 70],⟨areaIndex (3,5,7),true,(150137/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 77, 5, 84, 16],⟨areaIndex (1,5,8),true,(95969/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[92, 6, 84, 3, 22, 96, 54],⟨areaIndex (1,4,7),true,(148041/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 86, 13, 56, 104, 11, 54],⟨areaIndex (0,3,8),true,(156099/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 81, 12, 105, 57, 14, 77],⟨areaIndex (2,4,8),true,(7303/50000)⟩⟩, .regular ⟨.polynomial 25,[7, 110, 93],⟨areaIndex (0,2,3),true,(323503/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(323503/1000000)⟩, ⟨areaIndex (2,4,8),true,(7303/50000)⟩, ⟨areaIndex (0,3,8),true,(156099/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(148041/1000000)⟩, ⟨areaIndex (1,5,8),true,(95969/1000000)⟩, ⟨areaIndex (3,5,7),true,(150137/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(147971/1000000)⟩, ⟨areaIndex (1,2,7),true,(17859/125000)⟩, ⟨areaIndex (0,2,7),true,(137503/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(15429/50000)⟩, ⟨areaIndex (1,5,7),true,(323349/1000000)⟩, ⟨areaIndex (1,2,3),true,(324159/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[7, 100, 94],⟨areaIndex (1,2,3),true,(41109/125000)⟩⟩, .regular ⟨.polynomial 28,[5, 25, 83],⟨areaIndex (1,5,7),true,(32623/100000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 91, 85],⟨areaIndex (2,4,5),true,(16603/50000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(41109/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[81, 87, 110, 111, 24, 7, 2],⟨areaIndex (1,7,8),true,(142239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[82, 88, 111, 112, 13, 96, 14],⟨areaIndex (2,7,8),true,(124173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[83, 89, 112, 113, 117, 93, 11],⟨areaIndex (3,7,8),true,(12481/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[83, 101, 107, 14, 3, 65],⟨areaIndex (2,5,7),false,(619843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[66, 13, 17, 102, 129, 128, 127],⟨areaIndex (0,1,7),true,(112787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[67, 14, 18, 103, 9, 68],⟨areaIndex (0,2,7),true,(138669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[68, 15, 19, 104, 9, 6],⟨areaIndex (1,2,7),true,(14561/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 93, 5, 100, 7, 9],⟨areaIndex (1,5,8),true,(9829/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(9829/100000)⟩, ⟨areaIndex (1,2,7),true,(14561/100000)⟩, ⟨areaIndex (0,2,7),true,(138669/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(112787/1000000)⟩, ⟨areaIndex (2,5,7),false,(619843/1000000)⟩, ⟨areaIndex (3,7,8),true,(12481/125000)⟩,
   ⟨areaIndex (2,7,8),true,(124173/1000000)⟩, ⟨areaIndex (1,7,8),true,(142239/1000000)⟩, ⟨areaIndex (1,2,5),true,(41109/125000)⟩,
   ⟨areaIndex (2,4,5),true,(16603/50000)⟩, ⟨areaIndex (1,5,7),true,(32623/100000)⟩, ⟨areaIndex (1,2,3),true,(41109/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 94, 6, 101, 108, 100, 99],⟨areaIndex (3,4,8),true,(120907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 95, 7, 102, 27, 18],⟨areaIndex (3,5,8),true,(127507/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 96],⟨areaIndex (2,3,5),true,(349849/500000)⟩⟩, .regular ⟨.polynomial 16,[5, 126, 109],⟨areaIndex (0,2,3),true,(324669/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 122, 2],⟨areaIndex (0,3,5),true,(188303/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 117, 111],⟨areaIndex (1,2,3),true,(33161/100000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 13, 100],⟨areaIndex (1,5,7),true,(333529/1000000)⟩⟩, .regular ⟨.polynomial 20,[108, 13, 101],⟨areaIndex (2,5,7),true,(310173/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 104, 101],⟨areaIndex (3,8,9),true,(35731/125000)⟩⟩, .regular ⟨.polynomial 21,[5, 1, 80, 115, 79],⟨areaIndex (0,2,7),true,(34909/250000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 2, 18, 116, 80],⟨areaIndex (1,2,7),true,(36781/250000)⟩⟩, .regular ⟨.polynomial 23,[7, 111, 6, 119, 81],⟨areaIndex (0,3,4),true,(149137/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(149137/1000000)⟩, ⟨areaIndex (1,2,7),true,(36781/250000)⟩, ⟨areaIndex (0,2,7),true,(34909/250000)⟩,
   ⟨areaIndex (3,8,9),true,(35731/125000)⟩, ⟨areaIndex (2,5,7),true,(310173/1000000)⟩, ⟨areaIndex (1,5,7),true,(333529/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(33161/100000)⟩, ⟨areaIndex (0,3,5),true,(188303/500000)⟩, ⟨areaIndex (0,2,3),true,(324669/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(349849/500000)⟩, ⟨areaIndex (3,5,8),true,(127507/1000000)⟩, ⟨areaIndex (3,4,8),true,(120907/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[20, 106, 5, 113, 16],⟨areaIndex (1,5,8),true,(19877/200000)⟩⟩, .regular ⟨.polynomial 7,[121, 6, 113, 2, 22, 125, 83],⟨areaIndex (1,4,7),true,(151729/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 115, 13, 85, 133, 11, 83],⟨areaIndex (0,3,8),true,(6251/40000)⟩⟩, .regular ⟨.polynomial 8,[11, 110, 12, 134, 86, 14, 106],⟨areaIndex (2,4,8),true,(146567/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 139, 122],⟨areaIndex (0,2,3),true,(81409/250000)⟩⟩, .regular ⟨.polynomial 26,[6, 129, 123],⟨areaIndex (1,2,3),true,(83281/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 25, 112],⟨areaIndex (1,5,7),true,(10457/31250)⟩⟩, .regular ⟨.polynomial 9,[3, 120, 114],⟨areaIndex (2,4,5),true,(332567/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(83281/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[110, 116, 139, 140, 24, 7, 2],⟨areaIndex (1,7,8),true,(144043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[111, 117, 140, 141, 12, 125, 14],⟨areaIndex (2,7,8),true,(6231/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[111, 129, 135, 12, 2, 93],⟨areaIndex (2,5,7),false,(309637/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(309637/500000)⟩, ⟨areaIndex (2,7,8),true,(6231/50000)⟩, ⟨areaIndex (1,7,8),true,(144043/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(83281/250000)⟩, ⟨areaIndex (2,4,5),true,(332567/1000000)⟩, ⟨areaIndex (1,5,7),true,(10457/31250)⟩,
   ⟨areaIndex (1,2,3),true,(83281/250000)⟩, ⟨areaIndex (0,2,3),true,(81409/250000)⟩, ⟨areaIndex (2,4,8),true,(146567/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(6251/40000)⟩, ⟨areaIndex (1,4,7),true,(151729/1000000)⟩, ⟨areaIndex (1,5,8),true,(19877/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[94, 41, 16, 130, 157, 156, 155],⟨areaIndex (0,1,7),true,(112889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[95, 42, 17, 131, 8, 96],⟨areaIndex (0,2,7),true,(139967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[96, 43, 18, 132, 8, 5],⟨areaIndex (1,2,7),true,(148077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 121, 4, 128, 6, 8],⟨areaIndex (1,5,8),true,(100279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 122, 5, 129, 136, 128, 127],⟨areaIndex (3,4,8),true,(30233/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 123, 6, 130, 26, 46],⟨areaIndex (3,5,8),true,(15953/125000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 153, 136],⟨areaIndex (0,2,3),true,(325967/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 149, 1],⟨areaIndex (0,3,5),true,(376899/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 144, 138],⟨areaIndex (1,2,3),true,(334077/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 11, 127],⟨areaIndex (1,5,7),true,(168661/500000)⟩⟩,
   .regular ⟨.polynomial 20,[135, 11, 128],⟨areaIndex (2,5,7),true,(15531/50000)⟩⟩, .regular ⟨.polynomial 21,[4, 0, 106, 141, 105],⟨areaIndex (0,2,7),true,(140241/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(140241/1000000)⟩, ⟨areaIndex (2,5,7),true,(15531/50000)⟩, ⟨areaIndex (1,5,7),true,(168661/500000)⟩,
   ⟨areaIndex (1,2,3),true,(334077/1000000)⟩, ⟨areaIndex (0,3,5),true,(376899/1000000)⟩, ⟨areaIndex (0,2,3),true,(325967/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(15953/125000)⟩, ⟨areaIndex (3,4,8),true,(30233/250000)⟩, ⟨areaIndex (1,5,8),true,(100279/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(148077/1000000)⟩, ⟨areaIndex (0,2,7),true,(139967/1000000)⟩, ⟨areaIndex (0,1,7),true,(112889/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[3, 1, 15, 142, 106],⟨areaIndex (1,2,7),true,(18571/125000)⟩⟩, .regular ⟨.polynomial 23,[6, 137, 5, 145, 107],⟨areaIndex (0,3,4),true,(1867/12500)⟩⟩,
   .regular ⟨.polynomial 27,[17, 132, 4, 139, 14],⟨areaIndex (1,5,8),true,(25171/250000)⟩⟩, .regular ⟨.polynomial 7,[147, 5, 139, 2, 19, 151, 109],⟨areaIndex (1,4,7),true,(19137/125000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 141, 11, 111, 159, 37, 109],⟨areaIndex (0,3,8),true,(78157/500000)⟩⟩, .regular ⟨.polynomial 8,[10, 136, 38, 160, 112, 12, 132],⟨areaIndex (2,4,8),true,(18339/125000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 165, 148],⟨areaIndex (0,2,3),true,(326241/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 155, 149],⟨areaIndex (1,2,3),true,(41821/125000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 22, 138],⟨areaIndex (1,5,7),true,(337727/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 146, 140],⟨areaIndex (2,4,5),true,(41589/125000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(41821/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[136, 142, 165, 166, 22, 7, 2],⟨areaIndex (1,7,8),true,(144657/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(144657/1000000)⟩, ⟨areaIndex (1,2,5),true,(41821/125000)⟩, ⟨areaIndex (2,4,5),true,(41589/125000)⟩,
   ⟨areaIndex (1,5,7),true,(337727/1000000)⟩, ⟨areaIndex (1,2,3),true,(41821/125000)⟩, ⟨areaIndex (0,2,3),true,(326241/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(18339/125000)⟩, ⟨areaIndex (0,3,8),true,(78157/500000)⟩, ⟨areaIndex (1,4,7),true,(19137/125000)⟩,
   ⟨areaIndex (1,5,8),true,(25171/250000)⟩, ⟨areaIndex (0,3,4),true,(1867/12500)⟩, ⟨areaIndex (1,2,7),true,(18571/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[137, 143, 166, 167, 12, 151, 13],⟨areaIndex (2,7,8),true,(62373/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[137, 155, 161, 12, 2, 119],⟨areaIndex (2,5,7),false,(15477/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[120, 67, 15, 156, 183, 182, 181],⟨areaIndex (0,1,7),true,(112917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[121, 68, 16, 157, 8, 122],⟨areaIndex (0,2,7),true,(28067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[122, 69, 17, 158, 8, 5],⟨areaIndex (1,2,7),true,(37221/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 147, 4, 154, 6, 8],⟨areaIndex (1,5,8),true,(50497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 148, 5, 155, 162, 154, 153],⟨areaIndex (3,4,8),true,(120941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 149, 6, 156, 52, 72],⟨areaIndex (3,5,8),true,(7979/62500)⟩⟩,
   .regular ⟨.polynomial 16,[4, 179, 162],⟨areaIndex (0,2,3),true,(65267/200000)⟩⟩, .regular ⟨.polynomial 17,[16, 175, 1],⟨areaIndex (0,3,5),true,(188489/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 170, 164],⟨areaIndex (1,2,3),true,(83721/250000)⟩⟩, .regular ⟨.polynomial 19,[5, 11, 153],⟨areaIndex (1,5,7),true,(338651/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(338651/1000000)⟩, ⟨areaIndex (1,2,3),true,(83721/250000)⟩, ⟨areaIndex (0,3,5),true,(188489/500000)⟩,
   ⟨areaIndex (0,2,3),true,(65267/200000)⟩, ⟨areaIndex (3,5,8),true,(7979/62500)⟩, ⟨areaIndex (3,4,8),true,(120941/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(50497/500000)⟩, ⟨areaIndex (1,2,7),true,(37221/250000)⟩, ⟨areaIndex (0,2,7),true,(28067/200000)⟩,
   ⟨areaIndex (0,1,7),true,(112917/1000000)⟩, ⟨areaIndex (2,5,7),false,(15477/25000)⟩, ⟨areaIndex (2,7,8),true,(62373/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[161, 11, 154],⟨areaIndex (2,5,7),true,(155373/500000)⟩⟩, .regular ⟨.polynomial 21,[4, 0, 132, 167, 131],⟨areaIndex (0,2,7),true,(35103/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 1, 15, 168, 132],⟨areaIndex (1,2,7),true,(149039/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 163, 5, 171, 133],⟨areaIndex (0,3,4),true,(74711/500000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 158, 4, 165, 14],⟨areaIndex (1,5,8),true,(25283/250000)⟩⟩, .regular ⟨.polynomial 7,[173, 5, 165, 2, 19, 177, 135],⟨areaIndex (1,4,7),true,(4799/31250)⟩⟩,
   .regular ⟨.polynomial 24,[2, 167, 11, 137, 185, 63, 135],⟨areaIndex (0,3,8),true,(6253/40000)⟩⟩, .regular ⟨.polynomial 8,[10, 162, 64, 186, 138, 12, 158],⟨areaIndex (2,4,8),true,(146753/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 191, 174],⟨areaIndex (0,2,3),true,(81603/250000)⟩⟩, .regular ⟨.polynomial 26,[6, 181, 175],⟨areaIndex (1,2,3),true,(335039/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 22, 164],⟨areaIndex (1,5,7),true,(338789/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 172, 166],⟨areaIndex (2,4,5),true,(332753/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(332753/1000000)⟩, ⟨areaIndex (1,5,7),true,(338789/1000000)⟩, ⟨areaIndex (1,2,3),true,(335039/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(81603/250000)⟩, ⟨areaIndex (2,4,8),true,(146753/1000000)⟩, ⟨areaIndex (0,3,8),true,(6253/40000)⟩,
   ⟨areaIndex (1,4,7),true,(4799/31250)⟩, ⟨areaIndex (1,5,8),true,(25283/250000)⟩, ⟨areaIndex (0,3,4),true,(74711/500000)⟩,
   ⟨areaIndex (1,2,7),true,(149039/1000000)⟩, ⟨areaIndex (0,2,7),true,(35103/250000)⟩, ⟨areaIndex (2,5,7),true,(155373/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(335039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[162, 168, 191, 192, 22, 7, 2],⟨areaIndex (1,7,8),true,(72431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[163, 169, 192, 193, 12, 177, 13],⟨areaIndex (2,7,8),true,(124781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[163, 181, 187, 12, 2, 145],⟨areaIndex (2,5,7),false,(619017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[146, 93, 15, 182, 209, 208, 207],⟨areaIndex (0,1,7),true,(4517/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[147, 94, 16, 183, 8, 148],⟨areaIndex (0,2,7),true,(140439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[148, 95, 17, 184, 8, 5],⟨areaIndex (1,2,7),true,(7457/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 173, 4, 180, 6, 8],⟨areaIndex (1,5,8),true,(50617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 174, 5, 181, 188, 180, 179],⟨areaIndex (3,4,8),true,(7559/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 175, 6, 182, 78, 98],⟨areaIndex (3,5,8),true,(127677/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 205, 188],⟨areaIndex (0,2,3),true,(326439/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 201, 1],⟨areaIndex (0,3,5),true,(188501/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(188501/500000)⟩, ⟨areaIndex (0,2,3),true,(326439/1000000)⟩, ⟨areaIndex (3,5,8),true,(127677/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(7559/62500)⟩, ⟨areaIndex (1,5,8),true,(50617/500000)⟩, ⟨areaIndex (1,2,7),true,(7457/50000)⟩,
   ⟨areaIndex (0,2,7),true,(140439/1000000)⟩, ⟨areaIndex (0,1,7),true,(4517/40000)⟩, ⟨areaIndex (2,5,7),false,(619017/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(124781/1000000)⟩, ⟨areaIndex (1,7,8),true,(72431/500000)⟩, ⟨areaIndex (1,2,5),true,(335039/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 18,[5, 196, 190],⟨areaIndex (1,2,3),true,(16757/50000)⟩⟩, .regular ⟨.polynomial 19,[5, 11, 179],⟨areaIndex (1,5,7),true,(42387/125000)⟩⟩,
   .regular ⟨.polynomial 20,[187, 11, 180],⟨areaIndex (2,5,7),true,(310781/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 0, 158, 193, 157],⟨areaIndex (0,2,7),true,(7023/50000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 1, 15, 194, 158],⟨areaIndex (1,2,7),true,(37297/250000)⟩⟩, .regular ⟨.polynomial 23,[6, 189, 5, 197, 159],⟨areaIndex (0,3,4),true,(467/3125)⟩⟩,
   .regular ⟨.polynomial 27,[17, 184, 4, 191, 14],⟨areaIndex (1,5,8),true,(633/6250)⟩⟩, .regular ⟨.polynomial 7,[199, 5, 191, 2, 19, 203, 161],⟨areaIndex (1,4,7),true,(38431/250000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 193, 11, 163, 211, 89, 161],⟨areaIndex (0,3,8),true,(156329/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 188, 90, 212, 164, 12, 184],⟨areaIndex (2,4,8),true,(29353/200000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 217, 200],⟨areaIndex (0,2,3),true,(16323/50000)⟩⟩, .regular ⟨.polynomial 26,[6, 207, 201],⟨areaIndex (1,2,3),true,(83797/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(83797/250000)⟩, ⟨areaIndex (0,2,3),true,(16323/50000)⟩, ⟨areaIndex (2,4,8),true,(29353/200000)⟩,
   ⟨areaIndex (0,3,8),true,(156329/1000000)⟩, ⟨areaIndex (1,4,7),true,(38431/250000)⟩, ⟨areaIndex (1,5,8),true,(633/6250)⟩,
   ⟨areaIndex (0,3,4),true,(467/3125)⟩, ⟨areaIndex (1,2,7),true,(37297/250000)⟩, ⟨areaIndex (0,2,7),true,(7023/50000)⟩,
   ⟨areaIndex (2,5,7),true,(310781/1000000)⟩, ⟨areaIndex (1,5,7),true,(42387/125000)⟩, ⟨areaIndex (1,2,3),true,(16757/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[5, 22, 190],⟨areaIndex (1,5,7),true,(169571/500000)⟩⟩, .regular ⟨.polynomial 9,[3, 198, 192],⟨areaIndex (2,4,5),true,(66553/200000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(83797/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[188, 194, 217, 218, 22, 7, 2],⟨areaIndex (1,7,8),true,(144929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[189, 195, 218, 219, 12, 203, 13],⟨areaIndex (2,7,8),true,(124791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[189, 207, 213, 12, 2, 171],⟨areaIndex (2,5,7),false,(618997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[172, 119, 15, 208, 235, 234, 233],⟨areaIndex (0,1,7),true,(3529/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[173, 120, 16, 209, 8, 174],⟨areaIndex (0,2,7),true,(35117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[174, 121, 17, 210, 8, 5],⟨areaIndex (1,2,7),true,(7461/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 199, 4, 206, 6, 8],⟨areaIndex (1,5,8),true,(101313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 200, 5, 207, 214, 206, 205],⟨areaIndex (3,4,8),true,(24189/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 201, 6, 208, 104, 124],⟨areaIndex (3,5,8),true,(127681/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(127681/1000000)⟩, ⟨areaIndex (3,4,8),true,(24189/200000)⟩, ⟨areaIndex (1,5,8),true,(101313/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(7461/50000)⟩, ⟨areaIndex (0,2,7),true,(35117/250000)⟩, ⟨areaIndex (0,1,7),true,(3529/31250)⟩,
   ⟨areaIndex (2,5,7),false,(618997/1000000)⟩, ⟨areaIndex (2,7,8),true,(124791/1000000)⟩, ⟨areaIndex (1,7,8),true,(144929/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(83797/250000)⟩, ⟨areaIndex (2,4,5),true,(66553/200000)⟩, ⟨areaIndex (1,5,7),true,(169571/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[4, 231, 214],⟨areaIndex (0,2,3),true,(81617/250000)⟩⟩, .regular ⟨.polynomial 17,[16, 227, 1],⟨areaIndex (0,3,5),true,(37701/100000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 222, 216],⟨areaIndex (1,2,3),true,(16761/50000)⟩⟩, .regular ⟨.polynomial 19,[5, 11, 205],⟨areaIndex (1,5,7),true,(169621/500000)⟩⟩,
   .regular ⟨.polynomial 20,[213, 11, 206],⟨areaIndex (2,5,7),true,(310791/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 0, 184, 219, 183],⟨areaIndex (0,2,7),true,(70237/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 1, 15, 220, 184],⟨areaIndex (1,2,7),true,(74617/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 215, 5, 223, 185],⟨areaIndex (0,3,4),true,(29889/200000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 210, 4, 217, 14],⟨areaIndex (1,5,8),true,(6333/62500)⟩⟩, .regular ⟨.polynomial 7,[225, 5, 217, 2, 19, 229, 187],⟨areaIndex (1,4,7),true,(6151/40000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 219, 11, 189, 237, 115, 187],⟨areaIndex (0,3,8),true,(15633/100000)⟩⟩, .regular ⟨.polynomial 8,[10, 214, 116, 238, 190, 12, 210],⟨areaIndex (2,4,8),true,(146769/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(146769/1000000)⟩, ⟨areaIndex (0,3,8),true,(15633/100000)⟩, ⟨areaIndex (1,4,7),true,(6151/40000)⟩,
   ⟨areaIndex (1,5,8),true,(6333/62500)⟩, ⟨areaIndex (0,3,4),true,(29889/200000)⟩, ⟨areaIndex (1,2,7),true,(74617/500000)⟩,
   ⟨areaIndex (0,2,7),true,(70237/500000)⟩, ⟨areaIndex (2,5,7),true,(310791/1000000)⟩, ⟨areaIndex (1,5,7),true,(169621/500000)⟩,
   ⟨areaIndex (1,2,3),true,(16761/50000)⟩, ⟨areaIndex (0,3,5),true,(37701/100000)⟩, ⟨areaIndex (0,2,3),true,(81617/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[6, 243, 226],⟨areaIndex (0,2,3),true,(163237/500000)⟩⟩, .regular ⟨.polynomial 26,[6, 233, 227],⟨areaIndex (1,2,3),true,(167617/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 22, 216],⟨areaIndex (1,5,7),true,(339257/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 224, 218],⟨areaIndex (2,4,5),true,(332769/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(167617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[214, 220, 243, 244, 22, 7, 2],⟨areaIndex (1,7,8),true,(144951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[215, 221, 244, 245, 12, 229, 13],⟨areaIndex (2,7,8),true,(62397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[215, 233, 239, 12, 2, 197],⟨areaIndex (2,5,7),false,(618991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[198, 145, 15, 234, 7, 199],⟨areaIndex (0,2,7),true,(35119/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[199, 146, 16, 235, 7, 4],⟨areaIndex (1,2,7),true,(37311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[2, 224, 3, 231, 5, 7],⟨areaIndex (1,5,8),true,(50669/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 225, 4, 232, 128, 148],⟨areaIndex (3,5,8),true,(127683/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(127683/1000000)⟩, ⟨areaIndex (1,5,8),true,(50669/500000)⟩, ⟨areaIndex (1,2,7),true,(37311/250000)⟩,
   ⟨areaIndex (0,2,7),true,(35119/250000)⟩, ⟨areaIndex (2,5,7),false,(618991/1000000)⟩, ⟨areaIndex (2,7,8),true,(62397/500000)⟩,
   ⟨areaIndex (1,7,8),true,(144951/1000000)⟩, ⟨areaIndex (1,2,5),true,(167617/500000)⟩, ⟨areaIndex (2,4,5),true,(332769/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(339257/1000000)⟩, ⟨areaIndex (1,2,3),true,(167617/500000)⟩, ⟨areaIndex (0,2,3),true,(163237/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 16,[3, 255, 238],⟨areaIndex (0,2,3),true,(81619/250000)⟩⟩, .regular ⟨.polynomial 17,[14, 251, 1],⟨areaIndex (0,3,5),true,(377013/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 246, 240],⟨areaIndex (1,2,3),true,(83811/250000)⟩⟩, .regular ⟨.polynomial 19,[4, 9, 229],⟨areaIndex (1,5,7),true,(339289/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[237, 9, 230],⟨areaIndex (2,5,7),true,(155397/500000)⟩⟩, .regular ⟨.polynomial 21,[4, 0, 208, 243, 207],⟨areaIndex (0,2,7),true,(70239/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 1, 13, 244, 208],⟨areaIndex (1,2,7),true,(2332/15625)⟩⟩, .regular ⟨.polynomial 30,[14, 244, 253, 136, 227],⟨areaIndex (2,5,9),true,(69343/500000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 234, 4, 241, 12],⟨areaIndex (1,5,8),true,(101343/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 259, 138, 201, 16, 22, 228],⟨areaIndex (0,2,8),true,(77173/500000)⟩⟩,
   .regular ⟨.polynomial 7,[250, 6, 242, 3, 18, 254, 212],⟨areaIndex (1,4,7),true,(153791/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 3, 134, 214, 264, 244, 213],⟨areaIndex (0,8,9),true,(3511/25000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(3511/25000)⟩, ⟨areaIndex (1,4,7),true,(153791/1000000)⟩, ⟨areaIndex (0,2,8),true,(77173/500000)⟩,
   ⟨areaIndex (1,5,8),true,(101343/1000000)⟩, ⟨areaIndex (2,5,9),true,(69343/500000)⟩, ⟨areaIndex (1,2,7),true,(2332/15625)⟩,
   ⟨areaIndex (0,2,7),true,(70239/500000)⟩, ⟨areaIndex (2,5,7),true,(155397/500000)⟩, ⟨areaIndex (1,5,7),true,(339289/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(83811/250000)⟩, ⟨areaIndex (0,3,5),true,(377013/1000000)⟩, ⟨areaIndex (0,2,3),true,(81619/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 26,[5, 256, 250],⟨areaIndex (1,2,3),true,(20953/62500)⟩⟩, .regular ⟨.polynomial 28,[4, 19, 239],⟨areaIndex (1,5,7),true,(169647/500000)⟩⟩,
   .regular ⟨.polynomial 11,[1],⟨areaIndex (1,2,5),true,(20953/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[236, 242, 265, 266, 44, 4, 1],⟨areaIndex (1,7,8),true,(144957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[237, 243, 266, 267, 10, 251, 11],⟨areaIndex (2,7,8),true,(24959/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[237, 255, 261, 10, 209, 7, 30],⟨areaIndex (0,7,8),true,(118721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[238, 256, 262, 11, 3, 220],⟨areaIndex (2,5,7),false,(618989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[221, 168, 14, 257, 6, 4],⟨areaIndex (1,2,7),true,(149251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[1, 246, 3, 253, 5, 6],⟨areaIndex (1,5,8),true,(50673/500000)⟩⟩, .regular ⟨.polynomial 32,[271, 3, 247],⟨areaIndex (0,5,7),true,(304721/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 266, 260],⟨areaIndex (1,2,3),true,(335251/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 7, 249],⟨areaIndex (1,5,7),true,(339303/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(339303/1000000)⟩, ⟨areaIndex (1,2,3),true,(335251/1000000)⟩, ⟨areaIndex (0,5,7),true,(304721/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(50673/500000)⟩, ⟨areaIndex (1,2,7),true,(149251/1000000)⟩, ⟨areaIndex (2,5,7),false,(618989/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(118721/1000000)⟩, ⟨areaIndex (2,7,8),true,(24959/200000)⟩, ⟨areaIndex (1,7,8),true,(144957/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(20953/62500)⟩, ⟨areaIndex (1,5,7),true,(169647/500000)⟩, ⟨areaIndex (1,2,3),true,(20953/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 20,[257, 7, 250],⟨areaIndex (2,5,7),true,(62159/200000)⟩⟩, .regular ⟨.polynomial 22,[2, 0, 10, 263, 227],⟨areaIndex (1,2,7),true,(37313/250000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 252, 2, 259, 7],⟨areaIndex (1,5,8),true,(101347/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 271, 265],⟨areaIndex (1,2,3),true,(83813/250000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 12, 254],⟨areaIndex (1,5,7),true,(42413/125000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (1,2,5),true,(83813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[232, 179, 5, 268, 2, 0],⟨areaIndex (1,2,7),true,(149253/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(149253/1000000)⟩, ⟨areaIndex (1,2,5),true,(83813/250000)⟩, ⟨areaIndex (1,5,7),true,(42413/125000)⟩,
   ⟨areaIndex (1,2,3),true,(83813/250000)⟩, ⟨areaIndex (1,5,8),true,(101347/1000000)⟩, ⟨areaIndex (1,2,7),true,(37313/250000)⟩,
   ⟨areaIndex (2,5,7),true,(62159/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(377013/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(15633/100000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(304721/1000000)⟩, ⟨areaIndex (0,8,9),true,(3511/25000)⟩, ⟨areaIndex (1,2,3),true,(83813/250000)⟩,
   ⟨areaIndex (1,2,7),true,(149253/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(42413/125000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(150137/1000000)⟩, ⟨areaIndex (3,5,8),true,(127683/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(35731/125000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmStage0
