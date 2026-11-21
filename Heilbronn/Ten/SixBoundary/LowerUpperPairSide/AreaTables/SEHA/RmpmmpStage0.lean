module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmpStage0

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (84136739043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 7 0 3 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 1 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 1 3 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 8 0 2 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 0 2 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,5,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,4,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,5,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,8,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 8 1 2 3 4

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 4 1 7 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 1 3 4 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 8 2 3 4 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 9 0 3 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,3,4,7)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,4,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,3,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,5,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (4,8,9) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 3 4 7 8 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 4 0 1 3 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (1,3,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,3,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 5 1 3 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,2,4,5)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,3,5,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,5,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,3,4,7)

def clause69 : Clause := [(relation69.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 12],⟨areaIndex (4,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 42, 25],⟨areaIndex (0,2,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 42, 15],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 27, 25],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 27, 50, 39, 6],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 5,[51, 27, 50, 29, 5],⟨areaIndex (0,2,7),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 6, 51, 30, 52],⟨areaIndex (2,5,7),false,(126969/200000)⟩⟩, .regular ⟨.polynomial 6,[35, 29, 34, 31, 7],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 7,[42, 0, 41, 35, 11],⟨areaIndex (3,5,7),true,(160097/1000000)⟩⟩, .regular ⟨.polynomial 8,[51, 33, 50, 34, 19],⟨areaIndex (4,5,7),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 33, 49, 34, 20],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 10,[38, 23, 32, 2, 4],⟨areaIndex (3,5,8),true,(62559/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(62559/500000)⟩, ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (4,5,7),true,(114723/500000)⟩,
   ⟨areaIndex (3,5,7),true,(160097/1000000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (2,5,7),false,(126969/200000)⟩,
   ⟨areaIndex (0,2,7),true,(114723/500000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,2,7),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[53, 23, 48, 1, 11],⟨areaIndex (0,7,9),true,(125983/1000000)⟩⟩, .regular ⟨.polynomial 12,[44, 35, 43, 37, 9],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[57, 27, 54, 29, 11],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 14,[10, 33, 54, 41, 21],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 52, 38, 56, 40, 53, 12],⟨areaIndex (0,2,8),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 16,[61, 46, 35, 66, 56, 50, 23],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[69, 42, 51, 64, 67, 46, 20],⟨areaIndex (0,3,7),true,(57749/500000)⟩⟩, .regular ⟨.polynomial 18,[53, 43, 49, 47, 52, 44, 21],⟨areaIndex (3,5,7),true,(176193/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[66, 32, 44, 57, 61, 41, 18],⟨areaIndex (4,5,8),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 20,[67, 32, 5, 57, 16, 35, 25],⟨areaIndex (2,7,8),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[32, 5, 62],⟨areaIndex (2,4,8),false,(148507/250000)⟩⟩, .regular ⟨.polynomial 22,[66, 63, 8],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (2,4,8),false,(148507/250000)⟩, ⟨areaIndex (2,7,8),true,(93141/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(194549/1000000)⟩, ⟨areaIndex (3,5,7),true,(176193/1000000)⟩, ⟨areaIndex (0,3,7),true,(57749/500000)⟩,
   ⟨areaIndex (1,4,7),true,(125947/1000000)⟩, ⟨areaIndex (0,2,8),true,(194549/1000000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (1,2,7),true,(101837/1000000)⟩, ⟨areaIndex (0,7,9),true,(125983/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[5, 11, 40],⟨areaIndex (0,3,9),true,(334481/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 58, 17],⟨areaIndex (1,2,3),true,(305527/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 8, 50],⟨areaIndex (1,2,4),true,(20049/62500)⟩⟩, .regular ⟨.polynomial 26,[9, 56, 16],⟨areaIndex (1,4,9),true,(321591/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 6, 45],⟨areaIndex (2,3,8),true,(296831/1000000)⟩⟩, .regular ⟨.polynomial 28,[29, 53, 19],⟨areaIndex (2,5,7),false,(559131/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[54, 8, 44],⟨areaIndex (2,4,8),true,(279141/1000000)⟩⟩, .regular ⟨.polynomial 30,[52, 9, 43],⟨areaIndex (2,5,7),true,(279141/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[57],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 32,[51],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [72, 4] ⟨areaIndex (0,2,5),true,(126509/1000000)⟩, .regular ⟨.polynomial 34,[9],⟨areaIndex (1,2,5),true,(305527/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(305527/1000000)⟩, ⟨areaIndex (0,2,5),true,(126509/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(279141/1000000)⟩, ⟨areaIndex (2,4,8),true,(279141/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(559131/1000000)⟩, ⟨areaIndex (2,3,8),true,(296831/1000000)⟩, ⟨areaIndex (1,4,9),true,(321591/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(20049/62500)⟩, ⟨areaIndex (1,2,3),true,(305527/1000000)⟩, ⟨areaIndex (0,3,9),true,(334481/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[64],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 36,[63],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, false⟩,[49, 63, 80, 33, 48, 44],⟨areaIndex (0,5,7),false,(86757/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[50, 64, 81, 34, 5, 40],⟨areaIndex (2,5,7),false,(62029/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[51, 65, 82, 35, 16, 67, 59],⟨areaIndex (3,7,9),true,(59237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[52, 66, 83, 36, 81, 26],⟨areaIndex (4,7,9),true,(102689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[53, 12, 83, 26, 53],⟨areaIndex (0,2,8),false,(127359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[54, 13, 84, 27, 20, 72],⟨areaIndex (3,4,8),true,(25931/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[53, 0, 85, 88, 97, 19, 18],⟨areaIndex (1,2,8),true,(141241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[54, 1, 86, 89, 93, 78, 18],⟨areaIndex (1,8,9),true,(138423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[54, 35, 84, 90, 96, 80, 77],⟨areaIndex (1,7,8),true,(112653/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(112653/1000000)⟩, ⟨areaIndex (1,8,9),true,(138423/1000000)⟩, ⟨areaIndex (1,2,8),true,(141241/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25931/250000)⟩, ⟨areaIndex (0,2,8),false,(127359/250000)⟩, ⟨areaIndex (4,7,9),true,(102689/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(59237/500000)⟩, ⟨areaIndex (2,5,7),false,(62029/125000)⟩, ⟨areaIndex (0,5,7),false,(86757/125000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[54, 6, 35, 29, 100, 22, 83],⟨areaIndex (1,2,7),true,(25403/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[9, 61, 85, 86, 25, 69, 68],⟨areaIndex (3,4,8),true,(23829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[53, 42, 83, 1, 98, 33, 93],⟨areaIndex (0,7,8),true,(6663/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 31, 19, 43, 103, 102, 101],⟨areaIndex (0,1,7),true,(110899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 40, 73, 23, 104, 103, 102],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[53, 43, 21, 77, 63, 95],⟨areaIndex (0,4,7),false,(249813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[54, 44, 22, 78, 82, 81],⟨areaIndex (2,3,7),true,(110709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[55, 45, 23, 79, 16, 17],⟨areaIndex (3,4,7),false,(209109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[56, 46, 24, 80, 56],⟨areaIndex (4,5,7),false,(127359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[57, 36, 78, 26, 18, 19],⟨areaIndex (3,4,8),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[58, 37, 79, 27, 25, 24],⟨areaIndex (4,8,9),false,(298961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[36, 73, 37, 83, 85, 77, 74],⟨areaIndex (3,7,9),true,(122119/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(122119/1000000)⟩, ⟨areaIndex (4,8,9),false,(298961/500000)⟩, ⟨areaIndex (3,4,8),false,(6843/25000)⟩,
   ⟨areaIndex (4,5,7),false,(127359/250000)⟩, ⟨areaIndex (3,4,7),false,(209109/1000000)⟩, ⟨areaIndex (2,3,7),true,(110709/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(249813/500000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,1,7),true,(110899/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6663/62500)⟩, ⟨areaIndex (3,4,8),true,(23829/200000)⟩, ⟨areaIndex (1,2,7),true,(25403/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[19, 72, 38, 81, 24, 90],⟨areaIndex (1,5,8),true,(109547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[20, 73, 39, 82, 88, 41],⟨areaIndex (3,5,8),true,(40771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 73, 19, 76, 35, 16, 97],⟨areaIndex (1,2,7),true,(68357/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 41],⟨areaIndex (0,2,4),true,(706599/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 75],⟨areaIndex (0,4,9),true,(353229/500000)⟩⟩, .regular ⟨.polynomial 39,[108, 105, 15],⟨areaIndex (0,3,4),true,(61029/200000)⟩⟩,
   .regular ⟨.polynomial 40,[109, 103, 4],⟨areaIndex (0,3,5),true,(87271/250000)⟩⟩, .regular ⟨.polynomial 41,[107, 16, 81],⟨areaIndex (0,4,7),true,(4572/15625)⟩⟩,
   .regular ⟨.polynomial 42,[5, 101, 13],⟨areaIndex (1,2,3),true,(340423/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 51, 93],⟨areaIndex (1,2,4),true,(355661/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 22, 82],⟨areaIndex (1,5,7),true,(197/625)⟩⟩, .regular ⟨.polynomial 45,[88, 11, 82],⟨areaIndex (3,8,9),true,(308119/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(308119/1000000)⟩, ⟨areaIndex (1,5,7),true,(197/625)⟩, ⟨areaIndex (1,2,4),true,(355661/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(340423/1000000)⟩, ⟨areaIndex (0,4,7),true,(4572/15625)⟩, ⟨areaIndex (0,3,5),true,(87271/250000)⟩,
   ⟨areaIndex (0,3,4),true,(61029/200000)⟩, ⟨areaIndex (0,4,9),true,(353229/500000)⟩, ⟨areaIndex (0,2,4),true,(706599/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(68357/500000)⟩, ⟨areaIndex (3,5,8),true,(40771/250000)⟩, ⟨areaIndex (1,5,8),true,(109547/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[124, 56, 8, 107, 74],⟨areaIndex (0,2,9),true,(95859/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 41, 38, 97, 73],⟨areaIndex (0,2,7),true,(118541/500000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 42, 38, 98, 74],⟨areaIndex (1,2,7),true,(72423/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 59, 10, 99, 85],⟨areaIndex (4,7,9),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[126, 103, 9, 40, 77],⟨areaIndex (0,2,5),true,(5403/31250)⟩⟩, .regular ⟨.polynomial 48,[41, 89, 6, 98, 36],⟨areaIndex (1,5,8),true,(116331/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[121, 57, 118, 16, 20],⟨areaIndex (0,5,8),true,(12151/100000)⟩⟩, .regular ⟨.polynomial 14,[6, 97, 14, 105, 85],⟨areaIndex (2,4,9),true,(94793/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 120, 108, 27, 10, 123, 36],⟨areaIndex (1,3,4),true,(75039/500000)⟩⟩, .regular ⟨.polynomial 15,[106, 30, 49, 121, 105, 2, 24],⟨areaIndex (0,2,8),true,(218371/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[133, 106, 115, 18, 30, 110, 84],⟨areaIndex (0,3,7),true,(5987/50000)⟩⟩, .regular ⟨.polynomial 18,[117, 107, 12, 111, 116, 108, 85],⟨areaIndex (3,5,7),true,(181719/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(181719/1000000)⟩, ⟨areaIndex (0,3,7),true,(5987/50000)⟩, ⟨areaIndex (0,2,8),true,(218371/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(75039/500000)⟩, ⟨areaIndex (2,4,9),true,(94793/1000000)⟩, ⟨areaIndex (0,5,8),true,(12151/100000)⟩,
   ⟨areaIndex (1,5,8),true,(116331/1000000)⟩, ⟨areaIndex (0,2,5),true,(5403/31250)⟩, ⟨areaIndex (4,7,9),true,(105441/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(72423/500000)⟩, ⟨areaIndex (0,2,7),true,(118541/500000)⟩, ⟨areaIndex (0,2,9),true,(95859/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[36, 4, 95, 14, 37, 108, 61],⟨areaIndex (1,7,9),true,(95329/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 53, 104, 49, 118, 110, 48],⟨areaIndex (1,4,7),true,(5947/40000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 98, 110, 7, 18, 107, 84],⟨areaIndex (4,5,8),true,(40907/200000)⟩⟩, .regular ⟨.polynomial 20,[23, 98, 7, 36, 14, 101, 91],⟨areaIndex (2,7,8),true,(96273/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[116, 100, 108, 0, 113, 105, 51],⟨areaIndex (4,7,8),true,(93173/1000000)⟩⟩, .regular ⟨.polynomial 54,[23, 100, 129, 29, 132, 13, 31],⟨areaIndex (0,7,9),true,(180993/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[100, 8, 130],⟨areaIndex (2,4,8),false,(285103/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 37, 35],⟨areaIndex (0,3,4),false,(117799/200000)⟩⟩,
   .regular ⟨.polynomial 56,[132, 41, 3],⟨areaIndex (0,4,7),true,(292781/1000000)⟩⟩, .regular ⟨.polynomial 24,[18, 126, 38],⟨areaIndex (1,2,3),true,(69711/200000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 8, 118],⟨areaIndex (1,2,4),true,(386521/1000000)⟩⟩, .regular ⟨.polynomial 57,[128, 10, 35],⟨areaIndex (1,3,9),true,(19403/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(19403/62500)⟩, ⟨areaIndex (1,2,4),true,(386521/1000000)⟩, ⟨areaIndex (1,2,3),true,(69711/200000)⟩,
   ⟨areaIndex (0,4,7),true,(292781/1000000)⟩, ⟨areaIndex (0,3,4),false,(117799/200000)⟩, ⟨areaIndex (2,4,8),false,(285103/500000)⟩,
   ⟨areaIndex (0,7,9),true,(180993/1000000)⟩, ⟨areaIndex (4,7,8),true,(93173/1000000)⟩, ⟨areaIndex (2,7,8),true,(96273/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(40907/200000)⟩, ⟨areaIndex (1,4,7),true,(5947/40000)⟩, ⟨areaIndex (1,7,9),true,(95329/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[10, 11, 20],⟨areaIndex (1,4,9),true,(69889/200000)⟩⟩, .regular ⟨.polynomial 58,[19, 49, 109],⟨areaIndex (1,5,7),true,(5031/15625)⟩⟩,
   .regular ⟨.polynomial 29,[122, 10, 9],⟨areaIndex (2,4,8),true,(141223/500000)⟩⟩, .regular ⟨.polynomial 30,[120, 11, 111],⟨areaIndex (2,5,7),true,(282273/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(69711/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[111, 125, 8, 27, 111],⟨areaIndex (0,2,7),false,(123949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[112, 126, 9, 28, 25, 102],⟨areaIndex (2,5,7),false,(477557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[113, 127, 10, 29, 145, 128],⟨areaIndex (4,5,7),true,(48059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[114, 128, 11, 30, 39, 24],⟨areaIndex (4,7,9),true,(106007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[115, 6, 145, 23, 115],⟨areaIndex (0,2,8),false,(506131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[14, 56, 146, 149, 153, 10, 9],⟨areaIndex (1,8,9),true,(6713/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[114, 45, 28, 150, 55, 140, 9],⟨areaIndex (1,7,8),true,(1883/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(1883/15625)⟩, ⟨areaIndex (1,8,9),true,(6713/40000)⟩, ⟨areaIndex (0,2,8),false,(506131/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(106007/1000000)⟩, ⟨areaIndex (4,5,7),true,(48059/200000)⟩, ⟨areaIndex (2,5,7),false,(477557/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(123949/250000)⟩, ⟨areaIndex (1,2,5),true,(69711/200000)⟩, ⟨areaIndex (2,5,7),true,(282273/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(141223/500000)⟩, ⟨areaIndex (1,5,7),true,(5031/15625)⟩, ⟨areaIndex (1,4,9),true,(69889/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[112, 3, 18, 15, 160, 13, 143],⟨areaIndex (1,2,7),true,(1917/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[69, 121, 58, 30, 43, 129, 128],⟨areaIndex (3,4,8),true,(60713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[113, 55, 143, 1, 57, 28, 153],⟨areaIndex (0,7,8),true,(110751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[74, 27, 11, 56, 163, 162, 161],⟨areaIndex (0,1,7),true,(1111/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[112, 8, 12, 136, 122, 154],⟨areaIndex (0,4,7),false,(248247/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[113, 9, 13, 137, 18, 12],⟨areaIndex (1,2,7),true,(16053/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[114, 10, 14, 138, 142, 141],⟨areaIndex (2,3,7),true,(111129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[115, 11, 15, 139, 76, 77],⟨areaIndex (3,4,7),false,(104011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[116, 12, 16, 140, 116],⟨areaIndex (4,5,7),false,(7911/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[26, 28, 29, 141, 143, 135, 45],⟨areaIndex (3,7,9),true,(25617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[15, 130, 30, 139, 17, 20],⟨areaIndex (1,5,8),true,(130581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 131, 31, 140, 146, 35],⟨areaIndex (3,5,8),true,(85269/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(85269/500000)⟩, ⟨areaIndex (1,5,8),true,(130581/1000000)⟩, ⟨areaIndex (3,7,9),true,(25617/200000)⟩,
   ⟨areaIndex (4,5,7),false,(7911/15625)⟩, ⟨areaIndex (3,4,7),false,(104011/500000)⟩, ⟨areaIndex (2,3,7),true,(111129/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(16053/100000)⟩, ⟨areaIndex (0,4,7),false,(248247/500000)⟩, ⟨areaIndex (0,1,7),true,(1111/10000)⟩,
   ⟨areaIndex (0,7,8),true,(110751/1000000)⟩, ⟨areaIndex (3,4,8),true,(60713/500000)⟩, ⟨areaIndex (1,2,7),true,(1917/12500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[9, 32],⟨areaIndex (0,2,4),true,(356937/500000)⟩⟩, .regular ⟨.polynomial 38,[10, 132],⟨areaIndex (0,4,9),true,(710601/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[165, 162, 12],⟨areaIndex (0,3,4),true,(153713/500000)⟩⟩, .regular ⟨.polynomial 40,[166, 44, 3],⟨areaIndex (0,3,5),true,(48131/125000)⟩⟩,
   .regular ⟨.polynomial 41,[164, 13, 35],⟨areaIndex (0,4,7),true,(74231/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 158, 10],⟨areaIndex (1,2,3),true,(364659/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 40, 150],⟨areaIndex (1,2,4),true,(80441/200000)⟩⟩, .regular ⟨.polynomial 44,[8, 19, 139],⟨areaIndex (1,5,7),true,(344093/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[145, 10, 139],⟨areaIndex (3,8,9),true,(62817/200000)⟩⟩, .regular ⟨.polynomial 59,[40, 24, 140],⟨areaIndex (4,8,9),true,(14609/50000)⟩⟩,
   .regular ⟨.polynomial 4,[182, 50, 9, 165, 132],⟨areaIndex (0,2,9),true,(96929/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 31, 54, 155, 131],⟨areaIndex (0,2,7),true,(49363/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(49363/200000)⟩, ⟨areaIndex (0,2,9),true,(96929/1000000)⟩, ⟨areaIndex (4,8,9),true,(14609/50000)⟩,
   ⟨areaIndex (3,8,9),true,(62817/200000)⟩, ⟨areaIndex (1,5,7),true,(344093/1000000)⟩, ⟨areaIndex (1,2,4),true,(80441/200000)⟩,
   ⟨areaIndex (1,2,3),true,(364659/1000000)⟩, ⟨areaIndex (0,4,7),true,(74231/250000)⟩, ⟨areaIndex (0,3,5),true,(48131/125000)⟩,
   ⟨areaIndex (0,3,4),true,(153713/500000)⟩, ⟨areaIndex (0,4,9),true,(710601/1000000)⟩, ⟨areaIndex (0,2,4),true,(356937/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[5, 32, 31, 156, 132],⟨areaIndex (1,2,7),true,(10347/62500)⟩⟩, .regular ⟨.polynomial 9,[8, 53, 11, 157, 143],⟨areaIndex (4,7,9),true,(10689/100000)⟩⟩,
   .regular ⟨.polynomial 47,[184, 161, 10, 33, 135],⟨areaIndex (0,2,5),true,(8029/40000)⟩⟩, .regular ⟨.polynomial 48,[34, 147, 7, 156, 32],⟨areaIndex (1,5,8),true,(134887/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[179, 49, 176, 16, 78],⟨areaIndex (0,5,8),true,(31859/250000)⟩⟩, .regular ⟨.polynomial 14,[6, 155, 15, 163, 143],⟨areaIndex (2,4,9),true,(95409/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[149, 15, 8, 55, 4, 181, 144],⟨areaIndex (4,7,8),true,(93397/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 179, 167, 86, 12, 182, 33],⟨areaIndex (1,3,4),true,(164063/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[165, 29, 40, 180, 164, 3, 23],⟨areaIndex (0,2,8),true,(45413/200000)⟩⟩, .regular ⟨.polynomial 17,[192, 165, 174, 20, 29, 169, 143],⟨areaIndex (0,3,7),true,(120643/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[176, 166, 14, 170, 175, 167, 144],⟨areaIndex (3,5,7),true,(11633/62500)⟩⟩, .regular ⟨.polynomial 51,[35, 5, 154, 16, 36, 167, 52],⟨areaIndex (1,7,9),true,(22627/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(22627/200000)⟩, ⟨areaIndex (3,5,7),true,(11633/62500)⟩, ⟨areaIndex (0,3,7),true,(120643/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(45413/200000)⟩, ⟨areaIndex (1,3,4),true,(164063/1000000)⟩, ⟨areaIndex (4,7,8),true,(93397/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(95409/1000000)⟩, ⟨areaIndex (0,5,8),true,(31859/250000)⟩, ⟨areaIndex (1,5,8),true,(134887/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(8029/40000)⟩, ⟨areaIndex (4,7,9),true,(10689/100000)⟩, ⟨areaIndex (1,2,7),true,(10347/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[4, 44, 163, 43, 177, 169, 107],⟨areaIndex (1,4,7),true,(78979/500000)⟩⟩, .regular ⟨.polynomial 19,[24, 157, 169, 8, 20, 166, 43],⟨areaIndex (4,5,8),true,(106753/500000)⟩⟩,
   .regular ⟨.polynomial 20,[25, 157, 8, 35, 15, 7, 150],⟨areaIndex (2,7,8),true,(97723/1000000)⟩⟩, .regular ⟨.polynomial 21,[157, 6, 187],⟨areaIndex (2,4,8),false,(70189/125000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 35, 32],⟨areaIndex (0,3,4),false,(583873/1000000)⟩⟩, .regular ⟨.polynomial 56,[189, 38, 10],⟨areaIndex (0,4,7),true,(74287/250000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 183, 35],⟨areaIndex (1,2,3),true,(369681/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 6, 175],⟨areaIndex (1,2,4),true,(41651/100000)⟩⟩,
   .regular ⟨.polynomial 57,[185, 8, 34],⟨areaIndex (1,3,9),true,(16711/50000)⟩⟩, .regular ⟨.polynomial 26,[8, 9, 19],⟨areaIndex (1,4,9),true,(377983/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 46, 166],⟨areaIndex (1,5,7),true,(348399/1000000)⟩⟩, .regular ⟨.polynomial 29,[179, 8, 16],⟨areaIndex (2,4,8),true,(7103/25000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(7103/25000)⟩, ⟨areaIndex (1,5,7),true,(348399/1000000)⟩, ⟨areaIndex (1,4,9),true,(377983/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(16711/50000)⟩, ⟨areaIndex (1,2,4),true,(41651/100000)⟩, ⟨areaIndex (1,2,3),true,(369681/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(74287/250000)⟩, ⟨areaIndex (0,3,4),false,(583873/1000000)⟩, ⟨areaIndex (2,4,8),false,(70189/125000)⟩,
   ⟨areaIndex (2,7,8),true,(97723/1000000)⟩, ⟨areaIndex (4,5,8),true,(106753/500000)⟩, ⟨areaIndex (1,4,7),true,(78979/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[177, 9, 168],⟨areaIndex (2,5,7),true,(283723/1000000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(369681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[168, 182, 8, 26, 168],⟨areaIndex (0,2,7),false,(491429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[169, 183, 9, 27, 24, 159],⟨areaIndex (2,5,7),false,(235127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[170, 184, 10, 28, 202, 185],⟨areaIndex (4,5,7),true,(243733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[171, 185, 11, 29, 39, 23],⟨areaIndex (4,7,9),true,(53561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[172, 6, 202, 21, 172],⟨areaIndex (0,2,8),false,(504457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[14, 53, 203, 206, 210, 10, 9],⟨areaIndex (1,8,9),true,(88407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[171, 44, 27, 207, 52, 197, 9],⟨areaIndex (1,7,8),true,(123493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[125, 177, 54, 28, 42, 185, 184],⟨areaIndex (3,4,8),true,(30433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[169, 51, 199, 33, 113, 25, 209],⟨areaIndex (0,7,8),true,(1399/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[130, 24, 10, 52, 219, 218, 217],⟨areaIndex (0,1,7),true,(111193/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(111193/1000000)⟩, ⟨areaIndex (0,7,8),true,(1399/12500)⟩, ⟨areaIndex (3,4,8),true,(30433/250000)⟩,
   ⟨areaIndex (1,7,8),true,(123493/1000000)⟩, ⟨areaIndex (1,8,9),true,(88407/500000)⟩, ⟨areaIndex (0,2,8),false,(504457/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(53561/500000)⟩, ⟨areaIndex (4,5,7),true,(243733/1000000)⟩, ⟨areaIndex (2,5,7),false,(235127/500000)⟩,
   ⟨areaIndex (0,2,7),false,(491429/1000000)⟩, ⟨areaIndex (1,2,5),true,(369681/1000000)⟩, ⟨areaIndex (2,5,7),true,(283723/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[168, 7, 11, 192, 16, 10],⟨areaIndex (1,2,7),true,(86523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[169, 8, 12, 193, 197, 196],⟨areaIndex (2,3,7),true,(27831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[170, 9, 13, 194, 170],⟨areaIndex (4,5,7),false,(252427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[23, 32, 24, 195, 197, 189, 42],⟨areaIndex (3,7,9),true,(129617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[12, 184, 25, 193, 14, 17],⟨areaIndex (1,5,8),true,(142011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 185, 26, 194, 200, 30],⟨areaIndex (3,5,8),true,(87029/500000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 27],⟨areaIndex (0,2,4),true,(716493/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 186],⟨areaIndex (0,4,9),true,(71177/100000)⟩⟩,
   .regular ⟨.polynomial 39,[219, 216, 10],⟨areaIndex (0,3,4),true,(76933/250000)⟩⟩, .regular ⟨.polynomial 40,[220, 40, 3],⟨areaIndex (0,3,5),true,(197247/500000)⟩⟩,
   .regular ⟨.polynomial 41,[218, 11, 39],⟨areaIndex (0,4,7),true,(298317/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 212, 9],⟨areaIndex (1,2,3),true,(37737/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(37737/100000)⟩, ⟨areaIndex (0,4,7),true,(298317/1000000)⟩, ⟨areaIndex (0,3,5),true,(197247/500000)⟩,
   ⟨areaIndex (0,3,4),true,(76933/250000)⟩, ⟨areaIndex (0,4,9),true,(71177/100000)⟩, ⟨areaIndex (0,2,4),true,(716493/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(87029/500000)⟩, ⟨areaIndex (1,5,8),true,(142011/1000000)⟩, ⟨areaIndex (3,7,9),true,(129617/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(252427/500000)⟩, ⟨areaIndex (2,3,7),true,(27831/250000)⟩, ⟨areaIndex (1,2,7),true,(86523/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[11, 35, 204],⟨areaIndex (1,2,4),true,(106001/250000)⟩⟩, .regular ⟨.polynomial 44,[8, 16, 193],⟨areaIndex (1,5,7),true,(44813/125000)⟩⟩,
   .regular ⟨.polynomial 45,[199, 10, 193],⟨areaIndex (3,8,9),true,(315617/1000000)⟩⟩, .regular ⟨.polynomial 59,[44, 21, 194],⟨areaIndex (4,8,9),true,(293519/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[236, 46, 9, 219, 186],⟨areaIndex (0,2,9),true,(97317/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 28, 50, 209, 185],⟨areaIndex (0,2,7),true,(31471/125000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 29, 28, 210, 186],⟨areaIndex (1,2,7),true,(87729/500000)⟩⟩, .regular ⟨.polynomial 9,[8, 49, 11, 211, 197],⟨areaIndex (4,7,9),true,(26843/250000)⟩⟩,
   .regular ⟨.polynomial 47,[238, 215, 10, 30, 189],⟨areaIndex (0,2,5),true,(212467/1000000)⟩⟩, .regular ⟨.polynomial 48,[31, 201, 7, 210, 29],⟨areaIndex (1,5,8),true,(144009/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[233, 44, 230, 16, 132],⟨areaIndex (0,5,8),true,(823/6250)⟩⟩, .regular ⟨.polynomial 14,[6, 209, 15, 217, 197],⟨areaIndex (2,4,9),true,(95593/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(95593/1000000)⟩, ⟨areaIndex (0,5,8),true,(823/6250)⟩, ⟨areaIndex (1,5,8),true,(144009/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(212467/1000000)⟩, ⟨areaIndex (4,7,9),true,(26843/250000)⟩, ⟨areaIndex (1,2,7),true,(87729/500000)⟩,
   ⟨areaIndex (0,2,7),true,(31471/125000)⟩, ⟨areaIndex (0,2,9),true,(97317/1000000)⟩, ⟨areaIndex (4,8,9),true,(293519/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(315617/1000000)⟩, ⟨areaIndex (1,5,7),true,(44813/125000)⟩, ⟨areaIndex (1,2,4),true,(106001/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 60,[203, 15, 8, 50, 4, 235, 198],⟨areaIndex (4,7,8),true,(94031/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 233, 221, 140, 12, 236, 30],⟨areaIndex (1,3,4),true,(17097/100000)⟩⟩,
   .regular ⟨.polynomial 15,[219, 27, 37, 234, 218, 3, 23],⟨areaIndex (0,2,8),true,(230373/1000000)⟩⟩, .regular ⟨.polynomial 17,[246, 219, 228, 20, 27, 223, 197],⟨areaIndex (0,3,7),true,(120971/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[247, 40, 239, 15, 143, 224, 206],⟨areaIndex (1,3,8),true,(106739/1000000)⟩⟩, .regular ⟨.polynomial 18,[231, 221, 15, 225, 230, 222, 199],⟨areaIndex (3,5,7),true,(23541/125000)⟩⟩,
   .regular ⟨.polynomial 51,[33, 6, 209, 17, 34, 222, 50],⟨areaIndex (1,7,9),true,(120533/1000000)⟩⟩, .regular ⟨.polynomial 52,[5, 42, 218, 41, 232, 224, 162],⟨areaIndex (1,4,7),true,(162547/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[25, 212, 224, 9, 21, 221, 41],⟨areaIndex (4,5,8),true,(108483/500000)⟩⟩, .regular ⟨.polynomial 20,[26, 212, 9, 34, 16, 8, 205],⟨areaIndex (2,7,8),true,(98261/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[212, 7, 242],⟨areaIndex (2,4,8),false,(139551/250000)⟩⟩, .regular ⟨.polynomial 56,[243, 36, 10],⟨areaIndex (0,4,7),true,(298951/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(298951/1000000)⟩, ⟨areaIndex (2,4,8),false,(139551/250000)⟩, ⟨areaIndex (2,7,8),true,(98261/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(108483/500000)⟩, ⟨areaIndex (1,4,7),true,(162547/1000000)⟩, ⟨areaIndex (1,7,9),true,(120533/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(23541/125000)⟩, ⟨areaIndex (1,3,8),true,(106739/1000000)⟩, ⟨areaIndex (0,3,7),true,(120971/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(230373/1000000)⟩, ⟨areaIndex (1,3,4),true,(17097/100000)⟩, ⟨areaIndex (4,7,8),true,(94031/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[17, 237, 34],⟨areaIndex (1,2,3),true,(189891/500000)⟩⟩, .regular ⟨.polynomial 25,[18, 5, 229],⟨areaIndex (1,2,4),true,(86201/200000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 41, 218],⟨areaIndex (1,5,7),true,(180251/500000)⟩⟩, .regular ⟨.polynomial 29,[231, 5, 14],⟨areaIndex (2,4,8),true,(71323/250000)⟩⟩,
   .regular ⟨.polynomial 30,[229, 6, 220],⟨areaIndex (2,5,7),true,(284261/1000000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(189891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[220, 234, 6, 24, 220],⟨areaIndex (0,2,7),false,(244813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[221, 235, 7, 25, 22, 211],⟨areaIndex (2,5,7),false,(467213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[222, 236, 8, 26, 254, 237],⟨areaIndex (4,5,7),true,(7661/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[223, 237, 9, 27, 37, 21],⟨areaIndex (4,7,9),true,(107503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[224, 6, 254, 19, 224],⟨areaIndex (0,2,8),false,(100657/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[222, 41, 24, 258, 47, 248, 8],⟨areaIndex (1,7,8),true,(124863/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(124863/1000000)⟩, ⟨areaIndex (0,2,8),false,(100657/200000)⟩, ⟨areaIndex (4,7,9),true,(107503/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(7661/31250)⟩, ⟨areaIndex (2,5,7),false,(467213/1000000)⟩, ⟨areaIndex (0,2,7),false,(244813/500000)⟩,
   ⟨areaIndex (1,2,5),true,(189891/500000)⟩, ⟨areaIndex (2,5,7),true,(284261/1000000)⟩, ⟨areaIndex (2,4,8),true,(71323/250000)⟩,
   ⟨areaIndex (1,5,7),true,(180251/500000)⟩, ⟨areaIndex (1,2,4),true,(86201/200000)⟩, ⟨areaIndex (1,2,3),true,(189891/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[176, 228, 49, 25, 39, 236, 235],⟨areaIndex (3,4,8),true,(121773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[220, 47, 250, 30, 164, 22, 260],⟨areaIndex (0,7,8),true,(22473/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[181, 20, 9, 48, 270, 269, 268],⟨areaIndex (0,1,7),true,(111227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[219, 6, 10, 243, 13, 9],⟨areaIndex (1,2,7),true,(1119/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[220, 7, 11, 244, 248, 247],⟨areaIndex (2,3,7),true,(111397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[221, 8, 12, 245, 221],⟨areaIndex (4,5,7),false,(126079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[19, 29, 20, 246, 248, 240, 39],⟨areaIndex (3,7,9),true,(130089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[11, 235, 21, 244, 13, 16],⟨areaIndex (1,5,8),true,(29471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 236, 22, 245, 251, 26],⟨areaIndex (3,5,8),true,(175629/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 23],⟨areaIndex (0,2,4),true,(179369/250000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 237],⟨areaIndex (0,4,9),true,(142443/200000)⟩⟩, .regular ⟨.polynomial 39,[270, 267, 10],⟨areaIndex (0,3,4),true,(307773/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(307773/1000000)⟩, ⟨areaIndex (0,4,9),true,(142443/200000)⟩, ⟨areaIndex (0,2,4),true,(179369/250000)⟩,
   ⟨areaIndex (3,5,8),true,(175629/1000000)⟩, ⟨areaIndex (1,5,8),true,(29471/200000)⟩, ⟨areaIndex (3,7,9),true,(130089/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(126079/250000)⟩, ⟨areaIndex (2,3,7),true,(111397/1000000)⟩, ⟨areaIndex (1,2,7),true,(1119/6250)⟩,
   ⟨areaIndex (0,1,7),true,(111227/1000000)⟩, ⟨areaIndex (0,7,8),true,(22473/200000)⟩, ⟨areaIndex (3,4,8),true,(121773/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[271, 37, 3],⟨areaIndex (0,3,5),true,(400309/1000000)⟩⟩, .regular ⟨.polynomial 41,[269, 11, 36],⟨areaIndex (0,4,7),true,(74849/250000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 263, 9],⟨areaIndex (1,2,3),true,(383437/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 31, 255],⟨areaIndex (1,2,4),true,(434587/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[35, 8, 7],⟨areaIndex (1,3,5),true,(429723/1000000)⟩⟩, .regular ⟨.polynomial 63,[266, 34, 10],⟨areaIndex (1,3,9),true,(171811/500000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 18, 246],⟨areaIndex (1,5,7),true,(182609/500000)⟩⟩, .regular ⟨.polynomial 45,[252, 12, 246],⟨areaIndex (3,8,9),true,(316089/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[43, 22, 247],⟨areaIndex (4,8,9),true,(147267/500000)⟩⟩, .regular ⟨.polynomial 4,[289, 45, 11, 272, 239],⟨areaIndex (0,2,9),true,(97457/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 29, 49, 262, 238],⟨areaIndex (0,2,7),true,(253761/1000000)⟩⟩, .regular ⟨.polynomial 64,[29, 265, 274, 266, 242],⟨areaIndex (2,5,9),true,(35973/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(35973/250000)⟩, ⟨areaIndex (0,2,7),true,(253761/1000000)⟩, ⟨areaIndex (0,2,9),true,(97457/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(147267/500000)⟩, ⟨areaIndex (3,8,9),true,(316089/1000000)⟩, ⟨areaIndex (1,5,7),true,(182609/500000)⟩,
   ⟨areaIndex (1,3,9),true,(171811/500000)⟩, ⟨areaIndex (1,3,5),true,(429723/1000000)⟩, ⟨areaIndex (1,2,4),true,(434587/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(383437/1000000)⟩, ⟨areaIndex (0,4,7),true,(74849/250000)⟩, ⟨areaIndex (0,3,5),true,(400309/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 46,[8, 31, 30, 264, 240],⟨areaIndex (1,2,7),true,(36039/200000)⟩⟩, .regular ⟨.polynomial 9,[11, 49, 14, 265, 251],⟨areaIndex (4,7,9),true,(53799/500000)⟩⟩,
   .regular ⟨.polynomial 47,[292, 269, 13, 32, 243],⟨areaIndex (0,2,5),true,(109361/500000)⟩⟩, .regular ⟨.polynomial 48,[33, 255, 8, 264, 31],⟨areaIndex (1,5,8),true,(74147/500000)⟩⟩,
   .regular ⟨.polynomial 49,[287, 43, 284, 19, 186],⟨areaIndex (0,5,8),true,(133389/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 263, 18, 271, 251],⟨areaIndex (2,4,9),true,(47831/500000)⟩⟩,
   .regular ⟨.polynomial 60,[257, 18, 9, 50, 4, 289, 252],⟨areaIndex (4,7,8),true,(94341/1000000)⟩⟩, .regular ⟨.polynomial 50,[16, 287, 275, 194, 15, 290, 32],⟨areaIndex (1,3,4),true,(34889/200000)⟩⟩,
   .regular ⟨.polynomial 15,[273, 30, 39, 288, 272, 3, 26],⟨areaIndex (0,2,8),true,(46329/200000)⟩⟩, .regular ⟨.polynomial 17,[300, 273, 282, 23, 30, 277, 251],⟨areaIndex (0,3,7),true,(60547/500000)⟩⟩,
   .regular ⟨.polynomial 61,[301, 42, 293, 18, 197, 278, 260],⟨areaIndex (1,3,8),true,(108057/1000000)⟩⟩, .regular ⟨.polynomial 18,[18, 275, 16, 279, 284, 276, 253],⟨areaIndex (3,5,7),true,(47609/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(47609/250000)⟩, ⟨areaIndex (1,3,8),true,(108057/1000000)⟩, ⟨areaIndex (0,3,7),true,(60547/500000)⟩,
   ⟨areaIndex (0,2,8),true,(46329/200000)⟩, ⟨areaIndex (1,3,4),true,(34889/200000)⟩, ⟨areaIndex (4,7,8),true,(94341/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(47831/500000)⟩, ⟨areaIndex (0,5,8),true,(133389/1000000)⟩, ⟨areaIndex (1,5,8),true,(74147/500000)⟩,
   ⟨areaIndex (0,2,5),true,(109361/500000)⟩, ⟨areaIndex (4,7,9),true,(53799/500000)⟩, ⟨areaIndex (1,2,7),true,(36039/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 52,[4, 43, 271, 42, 285, 277, 215],⟨areaIndex (1,4,7),true,(164773/1000000)⟩⟩, .regular ⟨.polynomial 65,[2, 13, 17, 43, 19, 274, 216],⟨areaIndex (1,8,9),true,(18473/100000)⟩⟩,
   .regular ⟨.polynomial 19,[28, 266, 278, 9, 24, 275, 43],⟨areaIndex (4,5,8),true,(218481/1000000)⟩⟩, .regular ⟨.polynomial 20,[29, 266, 9, 37, 17, 8, 259],⟨areaIndex (2,7,8),true,(98471/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[266, 7, 296],⟨areaIndex (2,4,8),false,(139233/250000)⟩⟩, .regular ⟨.polynomial 56,[297, 39, 10],⟨areaIndex (0,4,7),true,(149853/500000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 291, 37],⟨areaIndex (1,2,3),true,(24037/62500)⟩⟩, .regular ⟨.polynomial 25,[18, 6, 283],⟨areaIndex (1,2,4),true,(27373/62500)⟩⟩,
   .regular ⟨.polynomial 58,[16, 44, 272],⟨areaIndex (1,5,7),true,(366157/1000000)⟩⟩, .regular ⟨.polynomial 29,[285, 5, 14],⟨areaIndex (2,4,8),true,(71453/250000)⟩⟩,
   .regular ⟨.polynomial 30,[283, 6, 274],⟨areaIndex (2,5,7),true,(284471/1000000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(24037/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(24037/62500)⟩, ⟨areaIndex (2,5,7),true,(284471/1000000)⟩, ⟨areaIndex (2,4,8),true,(71453/250000)⟩,
   ⟨areaIndex (1,5,7),true,(366157/1000000)⟩, ⟨areaIndex (1,2,4),true,(27373/62500)⟩, ⟨areaIndex (1,2,3),true,(24037/62500)⟩,
   ⟨areaIndex (0,4,7),true,(149853/500000)⟩, ⟨areaIndex (2,4,8),false,(139233/250000)⟩, ⟨areaIndex (2,7,8),true,(98471/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(218481/1000000)⟩, ⟨areaIndex (1,8,9),true,(18473/100000)⟩, ⟨areaIndex (1,4,7),true,(164773/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[274, 288, 6, 25, 274],⟨areaIndex (0,2,7),false,(488871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[275, 289, 7, 26, 22, 265],⟨areaIndex (2,5,7),false,(232899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[276, 290, 8, 27, 308, 291],⟨areaIndex (4,5,7),true,(245747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[277, 291, 9, 28, 40, 21],⟨areaIndex (4,7,9),true,(21531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[278, 6, 308, 19, 278],⟨areaIndex (0,2,8),false,(100553/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[276, 44, 24, 312, 50, 302, 8],⟨areaIndex (1,7,8),true,(251/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[230, 282, 52, 25, 42, 290, 289],⟨areaIndex (3,4,8),true,(60889/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[274, 50, 304, 30, 218, 22, 314],⟨areaIndex (0,7,8),true,(14067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[235, 20, 9, 51, 324, 323, 322],⟨areaIndex (0,1,7),true,(111241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[273, 6, 10, 297, 13, 9],⟨areaIndex (1,2,7),true,(181897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[274, 7, 11, 298, 302, 301],⟨areaIndex (2,3,7),true,(4457/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[275, 8, 12, 299, 275],⟨areaIndex (4,5,7),false,(252053/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(252053/500000)⟩, ⟨areaIndex (2,3,7),true,(4457/40000)⟩, ⟨areaIndex (1,2,7),true,(181897/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(111241/1000000)⟩, ⟨areaIndex (0,7,8),true,(14067/125000)⟩, ⟨areaIndex (3,4,8),true,(60889/500000)⟩,
   ⟨areaIndex (1,7,8),true,(251/2000)⟩, ⟨areaIndex (0,2,8),false,(100553/200000)⟩, ⟨areaIndex (4,7,9),true,(21531/200000)⟩,
   ⟨areaIndex (4,5,7),true,(245747/1000000)⟩, ⟨areaIndex (2,5,7),false,(232899/500000)⟩, ⟨areaIndex (0,2,7),false,(488871/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[19, 29, 20, 300, 302, 294, 40],⟨areaIndex (3,7,9),true,(32563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[11, 289, 21, 298, 13, 16],⟨areaIndex (1,5,8),true,(37473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 290, 22, 299, 305, 26],⟨areaIndex (3,5,8),true,(22073/125000)⟩⟩, .regular ⟨.polynomial 37,[7, 23],⟨areaIndex (0,2,4),true,(717857/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 291],⟨areaIndex (0,4,9),true,(356193/500000)⟩⟩, .regular ⟨.polynomial 0,[34, 293],⟨areaIndex (2,4,5),true,(694191/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[325, 322, 11],⟨areaIndex (0,3,4),true,(153889/500000)⟩⟩, .regular ⟨.polynomial 40,[326, 38, 4],⟨areaIndex (0,3,5),true,(402973/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[324, 12, 37],⟨areaIndex (0,4,7),true,(299877/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 318, 10],⟨areaIndex (1,2,3),true,(193161/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 33, 310],⟨areaIndex (1,2,4),true,(43967/100000)⟩⟩, .regular ⟨.polynomial 62,[36, 9, 8],⟨areaIndex (1,3,5),true,(434533/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(434533/1000000)⟩, ⟨areaIndex (1,2,4),true,(43967/100000)⟩, ⟨areaIndex (1,2,3),true,(193161/500000)⟩,
   ⟨areaIndex (0,4,7),true,(299877/1000000)⟩, ⟨areaIndex (0,3,5),true,(402973/1000000)⟩, ⟨areaIndex (0,3,4),true,(153889/500000)⟩,
   ⟨areaIndex (2,4,5),true,(694191/1000000)⟩, ⟨areaIndex (0,4,9),true,(356193/500000)⟩, ⟨areaIndex (0,2,4),true,(717857/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(22073/125000)⟩, ⟨areaIndex (1,5,8),true,(37473/250000)⟩, ⟨areaIndex (3,7,9),true,(32563/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 44,[10, 18, 300],⟨areaIndex (1,5,7),true,(46049/125000)⟩⟩, .regular ⟨.polynomial 45,[306, 12, 300],⟨areaIndex (3,8,9),true,(79063/250000)⟩⟩,
   .regular ⟨.polynomial 59,[43, 22, 301],⟨areaIndex (4,8,9),true,(73749/250000)⟩⟩, .regular ⟨.polynomial 4,[343, 45, 11, 326, 293],⟨areaIndex (0,2,9),true,(97511/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 29, 49, 316, 292],⟨areaIndex (0,2,7),true,(127357/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 30, 29, 317, 293],⟨areaIndex (1,2,7),true,(91223/500000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 48, 13, 318, 304],⟨areaIndex (4,7,9),true,(107691/1000000)⟩⟩, .regular ⟨.polynomial 47,[345, 322, 11, 31, 296],⟨areaIndex (0,2,5),true,(221701/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[32, 308, 7, 317, 30],⟨areaIndex (1,5,8),true,(75169/500000)⟩⟩, .regular ⟨.polynomial 49,[340, 42, 337, 18, 239],⟨areaIndex (0,5,8),true,(33557/250000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 316, 17, 324, 304],⟨areaIndex (2,4,9),true,(95689/1000000)⟩⟩, .regular ⟨.polynomial 60,[310, 16, 8, 49, 4, 342, 305],⟨areaIndex (4,7,8),true,(9447/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(9447/100000)⟩, ⟨areaIndex (2,4,9),true,(95689/1000000)⟩, ⟨areaIndex (0,5,8),true,(33557/250000)⟩,
   ⟨areaIndex (1,5,8),true,(75169/500000)⟩, ⟨areaIndex (0,2,5),true,(221701/1000000)⟩, ⟨areaIndex (4,7,9),true,(107691/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(91223/500000)⟩, ⟨areaIndex (0,2,7),true,(127357/500000)⟩, ⟨areaIndex (0,2,9),true,(97511/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(73749/250000)⟩, ⟨areaIndex (3,8,9),true,(79063/250000)⟩, ⟨areaIndex (1,5,7),true,(46049/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 50,[14, 340, 328, 247, 13, 343, 31],⟨areaIndex (1,3,4),true,(176099/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 29, 38, 341, 325, 3, 25],⟨areaIndex (0,2,8),true,(116107/500000)⟩⟩,
   .regular ⟨.polynomial 17,[353, 326, 335, 22, 29, 330, 304],⟨areaIndex (0,3,7),true,(60571/500000)⟩⟩, .regular ⟨.polynomial 61,[354, 41, 346, 16, 250, 331, 313],⟨areaIndex (1,3,8),true,(54341/500000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 328, 15, 332, 337, 22, 306],⟨areaIndex (3,5,7),true,(1197/6250)⟩⟩, .regular ⟨.polynomial 51,[35, 6, 316, 18, 51, 329, 48],⟨areaIndex (1,7,9),true,(31457/250000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 43, 325, 42, 339, 24, 269],⟨areaIndex (1,4,7),true,(33169/200000)⟩⟩, .regular ⟨.polynomial 19,[27, 319, 331, 9, 22, 328, 42],⟨areaIndex (4,5,8),true,(109571/500000)⟩⟩,
   .regular ⟨.polynomial 20,[28, 319, 9, 36, 16, 8, 312],⟨areaIndex (2,7,8),true,(49277/500000)⟩⟩, .regular ⟨.polynomial 21,[319, 7, 349],⟨areaIndex (2,4,8),false,(556363/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[350, 38, 10],⟨areaIndex (0,4,7),true,(150003/500000)⟩⟩, .regular ⟨.polynomial 24,[17, 344, 36],⟨areaIndex (1,2,3),true,(386871/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(386871/1000000)⟩, ⟨areaIndex (0,4,7),true,(150003/500000)⟩, ⟨areaIndex (2,4,8),false,(556363/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(49277/500000)⟩, ⟨areaIndex (4,5,8),true,(109571/500000)⟩, ⟨areaIndex (1,4,7),true,(33169/200000)⟩,
   ⟨areaIndex (1,7,9),true,(31457/250000)⟩, ⟨areaIndex (3,5,7),true,(1197/6250)⟩, ⟨areaIndex (1,3,8),true,(54341/500000)⟩,
   ⟨areaIndex (0,3,7),true,(60571/500000)⟩, ⟨areaIndex (0,2,8),true,(116107/500000)⟩, ⟨areaIndex (1,3,4),true,(176099/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 25,[18, 5, 336],⟨areaIndex (1,2,4),true,(441291/1000000)⟩⟩, .regular ⟨.polynomial 58,[16, 43, 325],⟨areaIndex (1,5,7),true,(184419/500000)⟩⟩,
   .regular ⟨.polynomial 29,[338, 5, 14],⟨areaIndex (2,4,8),true,(35753/125000)⟩⟩, .regular ⟨.polynomial 30,[336, 6, 327],⟨areaIndex (2,5,7),true,(142277/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(386871/1000000)⟩⟩, .regular ⟨.polynomial 36,[35],⟨areaIndex (2,3,4),false,(305809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[328, 342, 7, 25, 328],⟨areaIndex (0,2,7),false,(488571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[329, 343, 8, 26, 23, 319],⟨areaIndex (2,5,7),false,(14537/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[330, 344, 9, 27, 362, 38],⟨areaIndex (4,5,7),true,(7689/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[331, 345, 10, 28, 40, 22],⟨areaIndex (4,7,9),true,(21543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[332, 7, 362, 20, 332],⟨areaIndex (0,2,8),false,(502553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[330, 44, 25, 366, 50, 356, 9],⟨areaIndex (1,7,8),true,(62903/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(62903/500000)⟩, ⟨areaIndex (0,2,8),false,(502553/1000000)⟩, ⟨areaIndex (4,7,9),true,(21543/200000)⟩,
   ⟨areaIndex (4,5,7),true,(7689/31250)⟩, ⟨areaIndex (2,5,7),false,(14537/31250)⟩, ⟨areaIndex (0,2,7),false,(488571/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(305809/1000000)⟩, ⟨areaIndex (1,2,5),true,(386871/1000000)⟩, ⟨areaIndex (2,5,7),true,(142277/500000)⟩,
   ⟨areaIndex (2,4,8),true,(35753/125000)⟩, ⟨areaIndex (1,5,7),true,(184419/500000)⟩, ⟨areaIndex (1,2,4),true,(441291/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[284, 336, 52, 26, 41, 344, 343],⟨areaIndex (3,4,8),true,(121779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[328, 50, 358, 31, 272, 23, 368],⟨areaIndex (0,7,8),true,(28153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[289, 21, 10, 51, 378, 377, 376],⟨areaIndex (0,1,7),true,(55623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[327, 6, 11, 351, 14, 10],⟨areaIndex (1,2,7),true,(183251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[328, 7, 12, 352, 356, 355],⟨areaIndex (2,3,7),true,(27859/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[329, 8, 13, 353, 329],⟨areaIndex (4,5,7),false,(504023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[330, 22, 351, 15, 12, 292],⟨areaIndex (3,4,8),false,(34209/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[21, 31, 22, 355, 357, 349, 41],⟨areaIndex (3,7,9),true,(65159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[12, 344, 23, 353, 15, 18],⟨areaIndex (1,5,8),true,(75541/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 345, 24, 354, 360, 28],⟨areaIndex (3,5,8),true,(177033/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 25],⟨areaIndex (0,2,4),true,(11219/15625)⟩⟩, .regular ⟨.polynomial 38,[9, 346],⟨areaIndex (0,4,9),true,(356231/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(356231/500000)⟩, ⟨areaIndex (0,2,4),true,(11219/15625)⟩, ⟨areaIndex (3,5,8),true,(177033/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(75541/500000)⟩, ⟨areaIndex (3,7,9),true,(65159/500000)⟩, ⟨areaIndex (3,4,8),false,(34209/125000)⟩,
   ⟨areaIndex (4,5,7),false,(504023/1000000)⟩, ⟨areaIndex (2,3,7),true,(27859/250000)⟩, ⟨areaIndex (1,2,7),true,(183251/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(55623/500000)⟩, ⟨areaIndex (0,7,8),true,(28153/250000)⟩, ⟨areaIndex (3,4,8),true,(121779/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 0,[36, 348],⟨areaIndex (2,4,5),true,(8679/12500)⟩⟩, .regular ⟨.polynomial 39,[380, 377, 12],⟨areaIndex (0,3,4),true,(307779/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[381, 40, 4],⟨areaIndex (0,3,5),true,(404261/1000000)⟩⟩, .regular ⟨.polynomial 41,[379, 13, 39],⟨areaIndex (0,4,7),true,(150041/500000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 373, 11],⟨areaIndex (1,2,3),true,(387687/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 34, 365],⟨areaIndex (1,2,4),true,(27631/62500)⟩⟩,
   .regular ⟨.polynomial 62,[38, 9, 8],⟨areaIndex (1,3,5),true,(436797/1000000)⟩⟩, .regular ⟨.polynomial 63,[376, 37, 11],⟨areaIndex (1,3,9),true,(174573/500000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 20, 356],⟨areaIndex (1,5,7),true,(11559/31250)⟩⟩, .regular ⟨.polynomial 45,[362, 13, 356],⟨areaIndex (3,8,9),true,(158159/500000)⟩⟩,
   .regular ⟨.polynomial 59,[46, 24, 357],⟨areaIndex (4,8,9),true,(59037/200000)⟩⟩, .regular ⟨.polynomial 4,[399, 48, 12, 382, 349],⟨areaIndex (0,2,9),true,(97533/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(97533/1000000)⟩, ⟨areaIndex (4,8,9),true,(59037/200000)⟩, ⟨areaIndex (3,8,9),true,(158159/500000)⟩,
   ⟨areaIndex (1,5,7),true,(11559/31250)⟩, ⟨areaIndex (1,3,9),true,(174573/500000)⟩, ⟨areaIndex (1,3,5),true,(436797/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(27631/62500)⟩, ⟨areaIndex (1,2,3),true,(387687/1000000)⟩, ⟨areaIndex (0,4,7),true,(150041/500000)⟩,
   ⟨areaIndex (0,3,5),true,(404261/1000000)⟩, ⟨areaIndex (0,3,4),true,(307779/1000000)⟩, ⟨areaIndex (2,4,5),true,(8679/12500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 5,[13, 32, 52, 372, 348],⟨areaIndex (0,2,7),true,(255147/1000000)⟩⟩, .regular ⟨.polynomial 64,[32, 375, 384, 376, 352],⟨areaIndex (2,5,9),true,(72421/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 34, 33, 374, 350],⟨areaIndex (1,2,7),true,(183511/1000000)⟩⟩, .regular ⟨.polynomial 9,[11, 52, 15, 375, 361],⟨areaIndex (4,7,9),true,(107731/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[402, 379, 13, 35, 353],⟨areaIndex (0,2,5),true,(55783/250000)⟩⟩, .regular ⟨.polynomial 48,[36, 365, 8, 374, 33],⟨areaIndex (1,5,8),true,(151291/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[397, 46, 394, 20, 23],⟨areaIndex (0,5,8),true,(134629/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 373, 19, 381, 361],⟨areaIndex (2,4,9),true,(957/10000)⟩⟩,
   .regular ⟨.polynomial 60,[367, 18, 9, 53, 4, 399, 362],⟨areaIndex (4,7,8),true,(94521/1000000)⟩⟩, .regular ⟨.polynomial 50,[16, 397, 385, 304, 15, 400, 34],⟨areaIndex (1,3,4),true,(283/1600)⟩⟩,
   .regular ⟨.polynomial 15,[21, 32, 42, 398, 382, 3, 28],⟨areaIndex (0,2,8),true,(9299/40000)⟩⟩, .regular ⟨.polynomial 17,[410, 383, 392, 24, 32, 387, 361],⟨areaIndex (0,3,7),true,(121161/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(121161/1000000)⟩, ⟨areaIndex (0,2,8),true,(9299/40000)⟩, ⟨areaIndex (1,3,4),true,(283/1600)⟩,
   ⟨areaIndex (4,7,8),true,(94521/1000000)⟩, ⟨areaIndex (2,4,9),true,(957/10000)⟩, ⟨areaIndex (0,5,8),true,(134629/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(151291/1000000)⟩, ⟨areaIndex (0,2,5),true,(55783/250000)⟩, ⟨areaIndex (4,7,9),true,(107731/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(183511/1000000)⟩, ⟨areaIndex (2,5,9),true,(72421/500000)⟩, ⟨areaIndex (0,2,7),true,(255147/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 61,[411, 45, 403, 18, 307, 388, 370],⟨areaIndex (1,3,8),true,(54487/500000)⟩⟩, .regular ⟨.polynomial 18,[18, 385, 16, 389, 394, 24, 363],⟨areaIndex (3,5,7),true,(38407/200000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 46, 381, 45, 395, 25, 325],⟨areaIndex (1,4,7),true,(166351/1000000)⟩⟩, .regular ⟨.polynomial 65,[2, 13, 17, 46, 19, 384, 326],⟨areaIndex (1,8,9),true,(47031/250000)⟩⟩,
   .regular ⟨.polynomial 19,[29, 376, 388, 9, 24, 385, 45],⟨areaIndex (4,5,8),true,(109711/500000)⟩⟩, .regular ⟨.polynomial 20,[30, 376, 9, 39, 17, 8, 369],⟨areaIndex (2,7,8),true,(24647/250000)⟩⟩,
   .regular ⟨.polynomial 21,[376, 7, 406],⟨areaIndex (2,4,8),false,(278051/500000)⟩⟩, .regular ⟨.polynomial 56,[407, 41, 10],⟨areaIndex (0,4,7),true,(300133/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 401, 39],⟨areaIndex (1,2,3),true,(387947/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 6, 393],⟨areaIndex (1,2,4),true,(221431/500000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 46, 382],⟨areaIndex (1,5,7),true,(370097/1000000)⟩⟩, .regular ⟨.polynomial 29,[395, 5, 14],⟨areaIndex (2,4,8),true,(286109/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(286109/1000000)⟩, ⟨areaIndex (1,5,7),true,(370097/1000000)⟩, ⟨areaIndex (1,2,4),true,(221431/500000)⟩,
   ⟨areaIndex (1,2,3),true,(387947/1000000)⟩, ⟨areaIndex (0,4,7),true,(300133/1000000)⟩, ⟨areaIndex (2,4,8),false,(278051/500000)⟩,
   ⟨areaIndex (2,7,8),true,(24647/250000)⟩, ⟨areaIndex (4,5,8),true,(109711/500000)⟩, ⟨areaIndex (1,8,9),true,(47031/250000)⟩,
   ⟨areaIndex (1,4,7),true,(166351/1000000)⟩, ⟨areaIndex (3,5,7),true,(38407/200000)⟩, ⟨areaIndex (1,3,8),true,(54487/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 30,[393, 6, 384],⟨areaIndex (2,5,7),true,(71147/250000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(387947/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[37],⟨areaIndex (2,3,4),false,(3821/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[385, 399, 7, 26, 385],⟨areaIndex (0,2,7),false,(122111/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[386, 400, 8, 27, 23, 376],⟨areaIndex (2,5,7),false,(232453/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[387, 401, 9, 28, 419, 40],⟨areaIndex (4,5,7),true,(15387/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[388, 402, 10, 29, 42, 22],⟨areaIndex (4,7,9),true,(5387/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[389, 7, 419, 20, 389],⟨areaIndex (0,2,8),false,(125617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[387, 46, 25, 423, 53, 413, 9],⟨areaIndex (1,7,8),true,(125949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[384, 52, 414, 30, 328, 22, 424],⟨areaIndex (0,7,8),true,(112647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[345, 20, 9, 53, 434, 433, 432],⟨areaIndex (0,1,7),true,(6953/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[383, 5, 10, 407, 13, 9],⟨areaIndex (1,2,7),true,(11493/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11493/62500)⟩, ⟨areaIndex (0,1,7),true,(6953/62500)⟩, ⟨areaIndex (0,7,8),true,(112647/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(125949/1000000)⟩, ⟨areaIndex (0,2,8),false,(125617/250000)⟩, ⟨areaIndex (4,7,9),true,(5387/50000)⟩,
   ⟨areaIndex (4,5,7),true,(15387/62500)⟩, ⟨areaIndex (2,5,7),false,(232453/500000)⟩, ⟨areaIndex (0,2,7),false,(122111/250000)⟩,
   ⟨areaIndex (2,3,4),false,(3821/12500)⟩, ⟨areaIndex (1,2,5),true,(387947/1000000)⟩, ⟨areaIndex (2,5,7),true,(71147/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[384, 6, 11, 408, 412, 411],⟨areaIndex (2,3,7),true,(1393/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[385, 7, 12, 409, 385],⟨areaIndex (4,5,7),false,(503989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[386, 21, 407, 14, 11, 348],⟨areaIndex (3,4,8),false,(6841/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[20, 30, 21, 411, 413, 405, 41],⟨areaIndex (3,7,9),true,(65173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[11, 400, 22, 409, 14, 17],⟨areaIndex (1,5,8),true,(151639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 401, 23, 410, 416, 27],⟨areaIndex (3,5,8),true,(88621/500000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 24],⟨areaIndex (0,2,4),true,(143617/200000)⟩⟩, .regular ⟨.polynomial 38,[9, 402],⟨areaIndex (0,4,9),true,(712497/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[35, 404],⟨areaIndex (2,4,5),true,(694371/1000000)⟩⟩, .regular ⟨.polynomial 40,[436, 38, 3],⟨areaIndex (0,3,5),true,(404871/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[434, 12, 37],⟨areaIndex (0,4,7),true,(37521/125000)⟩⟩, .regular ⟨.polynomial 42,[11, 428, 10],⟨areaIndex (1,2,3),true,(48541/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(48541/125000)⟩, ⟨areaIndex (0,4,7),true,(37521/125000)⟩, ⟨areaIndex (0,3,5),true,(404871/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(694371/1000000)⟩, ⟨areaIndex (0,4,9),true,(712497/1000000)⟩, ⟨areaIndex (0,2,4),true,(143617/200000)⟩,
   ⟨areaIndex (3,5,8),true,(88621/500000)⟩, ⟨areaIndex (1,5,8),true,(151639/1000000)⟩, ⟨areaIndex (3,7,9),true,(65173/500000)⟩,
   ⟨areaIndex (3,4,8),false,(6841/25000)⟩, ⟨areaIndex (4,5,7),false,(503989/1000000)⟩, ⟨areaIndex (2,3,7),true,(1393/12500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 43,[12, 33, 420],⟨areaIndex (1,2,4),true,(443239/1000000)⟩⟩, .regular ⟨.polynomial 62,[36, 8, 7],⟨areaIndex (1,3,5),true,(87571/200000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 17, 410],⟨areaIndex (1,5,7),true,(92647/250000)⟩⟩, .regular ⟨.polynomial 45,[416, 11, 410],⟨areaIndex (3,8,9),true,(158173/500000)⟩⟩,
   .regular ⟨.polynomial 59,[43, 21, 411],⟨areaIndex (4,8,9),true,(295261/1000000)⟩⟩, .regular ⟨.polynomial 4,[453, 45, 10, 436, 403],⟨areaIndex (0,2,9),true,(97543/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 29, 49, 426, 402],⟨areaIndex (0,2,7),true,(63837/250000)⟩⟩, .regular ⟨.polynomial 46,[6, 30, 29, 427, 403],⟨areaIndex (1,2,7),true,(18401/100000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 48, 12, 428, 414],⟨areaIndex (4,7,9),true,(26937/250000)⟩⟩, .regular ⟨.polynomial 47,[455, 432, 11, 31, 406],⟨areaIndex (0,2,5),true,(22381/100000)⟩⟩,
   .regular ⟨.polynomial 48,[32, 418, 7, 427, 29],⟨areaIndex (1,5,8),true,(151737/1000000)⟩⟩, .regular ⟨.polynomial 49,[450, 42, 447, 17, 20],⟨areaIndex (0,5,8),true,(134811/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(134811/1000000)⟩, ⟨areaIndex (1,5,8),true,(151737/1000000)⟩, ⟨areaIndex (0,2,5),true,(22381/100000)⟩,
   ⟨areaIndex (4,7,9),true,(26937/250000)⟩, ⟨areaIndex (1,2,7),true,(18401/100000)⟩, ⟨areaIndex (0,2,7),true,(63837/250000)⟩,
   ⟨areaIndex (0,2,9),true,(97543/1000000)⟩, ⟨areaIndex (4,8,9),true,(295261/1000000)⟩, ⟨areaIndex (3,8,9),true,(158173/500000)⟩,
   ⟨areaIndex (1,5,7),true,(92647/250000)⟩, ⟨areaIndex (1,3,5),true,(87571/200000)⟩, ⟨areaIndex (1,2,4),true,(443239/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 14,[6, 426, 16, 434, 414],⟨areaIndex (2,4,9),true,(19141/200000)⟩⟩, .regular ⟨.polynomial 60,[420, 71, 8, 49, 4, 452, 415],⟨areaIndex (4,7,8),true,(47271/500000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 450, 438, 357, 13, 453, 30],⟨areaIndex (1,3,4),true,(35447/200000)⟩⟩, .regular ⟨.polynomial 15,[18, 29, 38, 451, 435, 3, 25],⟨areaIndex (0,2,8),true,(23259/100000)⟩⟩,
   .regular ⟨.polynomial 17,[463, 436, 445, 21, 29, 440, 414],⟨areaIndex (0,3,7),true,(12117/100000)⟩⟩, .regular ⟨.polynomial 61,[464, 41, 456, 16, 360, 441, 423],⟨areaIndex (1,3,8),true,(109109/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 438, 15, 442, 447, 21, 416],⟨areaIndex (3,5,7),true,(7691/40000)⟩⟩, .regular ⟨.polynomial 51,[34, 6, 426, 18, 51, 439, 48],⟨areaIndex (1,7,9),true,(63631/500000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 43, 435, 42, 449, 23, 379],⟨areaIndex (1,4,7),true,(166587/1000000)⟩⟩, .regular ⟨.polynomial 19,[26, 429, 441, 9, 22, 438, 41],⟨areaIndex (4,5,8),true,(27443/125000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 429, 9, 36, 16, 8, 422],⟨areaIndex (2,7,8),true,(98603/1000000)⟩⟩, .regular ⟨.polynomial 21,[429, 7, 459],⟨areaIndex (2,4,8),false,(555987/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(555987/1000000)⟩, ⟨areaIndex (2,7,8),true,(98603/1000000)⟩, ⟨areaIndex (4,5,8),true,(27443/125000)⟩,
   ⟨areaIndex (1,4,7),true,(166587/1000000)⟩, ⟨areaIndex (1,7,9),true,(63631/500000)⟩, ⟨areaIndex (3,5,7),true,(7691/40000)⟩,
   ⟨areaIndex (1,3,8),true,(109109/1000000)⟩, ⟨areaIndex (0,3,7),true,(12117/100000)⟩, ⟨areaIndex (0,2,8),true,(23259/100000)⟩,
   ⟨areaIndex (1,3,4),true,(35447/200000)⟩, ⟨areaIndex (4,7,8),true,(47271/500000)⟩, ⟨areaIndex (2,4,9),true,(19141/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 56,[460, 38, 10],⟨areaIndex (0,4,7),true,(300189/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 454, 36],⟨areaIndex (1,2,3),true,(7769/20000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 5, 446],⟨areaIndex (1,2,4),true,(443597/1000000)⟩⟩, .regular ⟨.polynomial 58,[16, 42, 435],⟨areaIndex (1,5,7),true,(185343/500000)⟩⟩,
   .regular ⟨.polynomial 29,[448, 5, 14],⟨areaIndex (2,4,8),true,(57229/200000)⟩⟩, .regular ⟨.polynomial 30,[446, 6, 437],⟨areaIndex (2,5,7),true,(284603/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(7769/20000)⟩⟩, .regular ⟨.polynomial 36,[34],⟨areaIndex (2,3,4),false,(305629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[438, 452, 7, 25, 438],⟨areaIndex (0,2,7),false,(122097/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[439, 453, 8, 26, 23, 429],⟨areaIndex (2,5,7),false,(232389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[440, 454, 9, 27, 472, 37],⟨areaIndex (4,5,7),true,(246253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[441, 455, 10, 28, 39, 22],⟨areaIndex (4,7,9),true,(13469/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(13469/125000)⟩, ⟨areaIndex (4,5,7),true,(246253/1000000)⟩, ⟨areaIndex (2,5,7),false,(232389/500000)⟩,
   ⟨areaIndex (0,2,7),false,(122097/250000)⟩, ⟨areaIndex (2,3,4),false,(305629/1000000)⟩, ⟨areaIndex (1,2,5),true,(7769/20000)⟩,
   ⟨areaIndex (2,5,7),true,(284603/1000000)⟩, ⟨areaIndex (2,4,8),true,(57229/200000)⟩, ⟨areaIndex (1,5,7),true,(185343/500000)⟩,
   ⟨areaIndex (1,2,4),true,(443597/1000000)⟩, ⟨areaIndex (1,2,3),true,(7769/20000)⟩, ⟨areaIndex (0,4,7),true,(300189/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[442, 7, 472, 20, 442],⟨areaIndex (0,2,8),false,(15701/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[440, 43, 25, 476, 50, 466, 9],⟨areaIndex (1,7,8),true,(1969/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[437, 49, 467, 30, 381, 22, 477],⟨areaIndex (0,7,8),true,(112663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[398, 20, 9, 50, 487, 486, 485],⟨areaIndex (0,1,7),true,(111249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[436, 5, 10, 460, 13, 9],⟨areaIndex (1,2,7),true,(92093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[437, 6, 11, 461, 465, 464],⟨areaIndex (2,3,7),true,(55721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[438, 7, 12, 462, 438],⟨areaIndex (4,5,7),false,(251987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[439, 21, 460, 14, 11, 401],⟨areaIndex (3,4,8),false,(273627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[20, 30, 21, 464, 466, 458, 40],⟨areaIndex (3,7,9),true,(130359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[11, 453, 22, 462, 14, 17],⟨areaIndex (1,5,8),true,(151899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 454, 23, 463, 469, 27],⟨areaIndex (3,5,8),true,(177339/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 24],⟨areaIndex (0,2,4),true,(179529/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(179529/250000)⟩, ⟨areaIndex (3,5,8),true,(177339/1000000)⟩, ⟨areaIndex (1,5,8),true,(151899/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(130359/1000000)⟩, ⟨areaIndex (3,4,8),false,(273627/1000000)⟩, ⟨areaIndex (4,5,7),false,(251987/500000)⟩,
   ⟨areaIndex (2,3,7),true,(55721/500000)⟩, ⟨areaIndex (1,2,7),true,(92093/500000)⟩, ⟨areaIndex (0,1,7),true,(111249/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(112663/1000000)⟩, ⟨areaIndex (1,7,8),true,(1969/15625)⟩, ⟨areaIndex (0,2,8),false,(15701/31250)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 38,[9, 455],⟨areaIndex (0,4,9),true,(712513/1000000)⟩⟩, .regular ⟨.polynomial 0,[35, 457],⟨areaIndex (2,4,5),true,(86799/125000)⟩⟩,
   .regular ⟨.polynomial 40,[489, 38, 3],⟨areaIndex (0,3,5),true,(8103/20000)⟩⟩, .regular ⟨.polynomial 41,[487, 12, 37],⟨areaIndex (0,4,7),true,(60041/200000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 481, 10],⟨areaIndex (1,2,3),true,(97157/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 32, 473],⟨areaIndex (1,2,4),true,(443773/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[36, 8, 7],⟨areaIndex (1,3,5),true,(438347/1000000)⟩⟩, .regular ⟨.polynomial 63,[484, 35, 10],⟨areaIndex (1,3,9),true,(350621/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 18, 464],⟨areaIndex (1,5,7),true,(74183/200000)⟩⟩, .regular ⟨.polynomial 45,[470, 12, 464],⟨areaIndex (3,8,9),true,(316359/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[44, 22, 465],⟨areaIndex (4,8,9),true,(147647/500000)⟩⟩, .regular ⟨.polynomial 4,[507, 46, 11, 490, 457],⟨areaIndex (0,2,9),true,(97547/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(97547/1000000)⟩, ⟨areaIndex (4,8,9),true,(147647/500000)⟩, ⟨areaIndex (3,8,9),true,(316359/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(74183/200000)⟩, ⟨areaIndex (1,3,9),true,(350621/1000000)⟩, ⟨areaIndex (1,3,5),true,(438347/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(443773/1000000)⟩, ⟨areaIndex (1,2,3),true,(97157/250000)⟩, ⟨areaIndex (0,4,7),true,(60041/200000)⟩,
   ⟨areaIndex (0,3,5),true,(8103/20000)⟩, ⟨areaIndex (2,4,5),true,(86799/125000)⟩, ⟨areaIndex (0,4,9),true,(712513/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 5,[12, 30, 50, 480, 456],⟨areaIndex (0,2,7),true,(127721/500000)⟩⟩, .regular ⟨.polynomial 64,[30, 483, 492, 484, 460],⟨areaIndex (2,5,9),true,(72527/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 32, 31, 482, 458],⟨areaIndex (1,2,7),true,(184243/1000000)⟩⟩, .regular ⟨.polynomial 9,[11, 50, 14, 483, 469],⟨areaIndex (4,7,9),true,(21551/200000)⟩⟩,
   .regular ⟨.polynomial 47,[510, 487, 13, 33, 461],⟨areaIndex (0,2,5),true,(1793/8000)⟩⟩, .regular ⟨.polynomial 48,[34, 473, 8, 482, 31],⟨areaIndex (1,5,8),true,(30389/200000)⟩⟩,
   .regular ⟨.polynomial 49,[505, 44, 502, 19, 22],⟨areaIndex (0,5,8),true,(33723/250000)⟩⟩, .regular ⟨.polynomial 14,[7, 481, 18, 489, 469],⟨areaIndex (2,4,9),true,(23927/250000)⟩⟩,
   .regular ⟨.polynomial 60,[475, 126, 9, 51, 4, 507, 470],⟨areaIndex (4,7,8),true,(11819/125000)⟩⟩, .regular ⟨.polynomial 50,[16, 505, 493, 412, 15, 508, 32],⟨areaIndex (1,3,4),true,(88701/500000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 31, 40, 506, 490, 3, 27],⟨areaIndex (0,2,8),true,(232641/1000000)⟩⟩, .regular ⟨.polynomial 17,[518, 491, 500, 23, 31, 495, 469],⟨areaIndex (0,3,7),true,(60587/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(60587/500000)⟩, ⟨areaIndex (0,2,8),true,(232641/1000000)⟩, ⟨areaIndex (1,3,4),true,(88701/500000)⟩,
   ⟨areaIndex (4,7,8),true,(11819/125000)⟩, ⟨areaIndex (2,4,9),true,(23927/250000)⟩, ⟨areaIndex (0,5,8),true,(33723/250000)⟩,
   ⟨areaIndex (1,5,8),true,(30389/200000)⟩, ⟨areaIndex (0,2,5),true,(1793/8000)⟩, ⟨areaIndex (4,7,9),true,(21551/200000)⟩,
   ⟨areaIndex (1,2,7),true,(184243/1000000)⟩, ⟨areaIndex (2,5,9),true,(72527/500000)⟩, ⟨areaIndex (0,2,7),true,(127721/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 61,[519, 43, 511, 18, 415, 496, 478],⟨areaIndex (1,3,8),true,(27293/250000)⟩⟩, .regular ⟨.polynomial 18,[18, 493, 16, 497, 502, 23, 471],⟨areaIndex (3,5,7),true,(96193/500000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 44, 489, 43, 503, 24, 433],⟨areaIndex (1,4,7),true,(20837/125000)⟩⟩, .regular ⟨.polynomial 65,[2, 13, 17, 44, 19, 492, 434],⟨areaIndex (1,8,9),true,(188901/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[28, 484, 496, 9, 24, 493, 43],⟨areaIndex (4,5,8),true,(219597/1000000)⟩⟩, .regular ⟨.polynomial 20,[29, 484, 9, 38, 17, 8, 477],⟨areaIndex (2,7,8),true,(9861/100000)⟩⟩,
   .regular ⟨.polynomial 21,[484, 7, 514],⟨areaIndex (2,4,8),false,(17373/31250)⟩⟩, .regular ⟨.polynomial 56,[515, 40, 10],⟨areaIndex (0,4,7),true,(60043/200000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 509, 38],⟨areaIndex (1,2,3),true,(77737/200000)⟩⟩, .regular ⟨.polynomial 66,[479, 50, 31],⟨areaIndex (1,4,5),true,(3837/12500)⟩⟩,
   .regular ⟨.polynomial 25,[19, 7, 502],⟨areaIndex (1,2,4),true,(443939/1000000)⟩⟩, .regular ⟨.polynomial 58,[17, 45, 491],⟨areaIndex (1,5,7),true,(370961/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(370961/1000000)⟩, ⟨areaIndex (1,2,4),true,(443939/1000000)⟩, ⟨areaIndex (1,4,5),true,(3837/12500)⟩,
   ⟨areaIndex (1,2,3),true,(77737/200000)⟩, ⟨areaIndex (0,4,7),true,(60043/200000)⟩, ⟨areaIndex (2,4,8),false,(17373/31250)⟩,
   ⟨areaIndex (2,7,8),true,(9861/100000)⟩, ⟨areaIndex (4,5,8),true,(219597/1000000)⟩, ⟨areaIndex (1,8,9),true,(188901/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(20837/125000)⟩, ⟨areaIndex (3,5,7),true,(96193/500000)⟩, ⟨areaIndex (1,3,8),true,(27293/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 29,[504, 6, 15],⟨areaIndex (2,4,8),true,(143081/500000)⟩⟩, .regular ⟨.polynomial 30,[502, 7, 493],⟨areaIndex (2,5,7),true,(28461/100000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(77737/200000)⟩⟩, .regular ⟨.polynomial 36,[37],⟨areaIndex (2,3,4),false,(38201/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[494, 508, 8, 27, 494],⟨areaIndex (0,2,7),false,(244181/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[495, 509, 9, 28, 24, 485],⟨areaIndex (2,5,7),false,(464719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[496, 510, 10, 29, 528, 40],⟨areaIndex (4,5,7),true,(246281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[497, 511, 11, 30, 42, 23],⟨areaIndex (4,7,9),true,(107757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[498, 7, 528, 21, 498],⟨areaIndex (0,2,8),false,(100483/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[496, 46, 26, 532, 53, 522, 9],⟨areaIndex (1,7,8),true,(126047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[493, 52, 523, 31, 437, 23, 533],⟨areaIndex (0,7,8),true,(11267/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[454, 21, 9, 53, 543, 542, 541],⟨areaIndex (0,1,7),true,(89/800)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(89/800)⟩, ⟨areaIndex (0,7,8),true,(11267/100000)⟩, ⟨areaIndex (1,7,8),true,(126047/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(100483/200000)⟩, ⟨areaIndex (4,7,9),true,(107757/1000000)⟩, ⟨areaIndex (4,5,7),true,(246281/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(464719/1000000)⟩, ⟨areaIndex (0,2,7),false,(244181/500000)⟩, ⟨areaIndex (2,3,4),false,(38201/125000)⟩,
   ⟨areaIndex (1,2,5),true,(77737/200000)⟩, ⟨areaIndex (2,5,7),true,(28461/100000)⟩, ⟨areaIndex (2,4,8),true,(143081/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[492, 5, 10, 516, 502, 534],⟨areaIndex (0,4,7),false,(494157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[493, 6, 11, 517, 14, 10],⟨areaIndex (1,2,7),true,(7373/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[494, 7, 12, 518, 496, 16],⟨areaIndex (1,4,7),false,(411163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[495, 8, 13, 519, 523, 522],⟨areaIndex (2,3,7),true,(111443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[496, 9, 14, 520, 12, 458],⟨areaIndex (3,4,7),false,(207101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[497, 10, 15, 521, 497],⟨areaIndex (4,5,7),false,(503967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[498, 25, 519, 17, 14, 460],⟨areaIndex (3,4,8),false,(136811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[24, 34, 25, 523, 525, 517, 45],⟨areaIndex (3,7,9),true,(32591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[14, 512, 26, 521, 17, 20],⟨areaIndex (1,5,8),true,(152021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 513, 27, 522, 528, 31],⟨areaIndex (3,5,8),true,(22173/125000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 28],⟨areaIndex (0,2,4),true,(71813/100000)⟩⟩, .regular ⟨.polynomial 38,[12, 514],⟨areaIndex (0,4,9),true,(17813/25000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(17813/25000)⟩, ⟨areaIndex (0,2,4),true,(71813/100000)⟩, ⟨areaIndex (3,5,8),true,(22173/125000)⟩,
   ⟨areaIndex (1,5,8),true,(152021/1000000)⟩, ⟨areaIndex (3,7,9),true,(32591/250000)⟩, ⟨areaIndex (3,4,8),false,(136811/500000)⟩,
   ⟨areaIndex (4,5,7),false,(503967/1000000)⟩, ⟨areaIndex (3,4,7),false,(207101/1000000)⟩, ⟨areaIndex (2,3,7),true,(111443/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(411163/1000000)⟩, ⟨areaIndex (1,2,7),true,(7373/40000)⟩, ⟨areaIndex (0,4,7),false,(494157/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 0,[39, 516],⟨areaIndex (2,4,5),true,(347201/500000)⟩⟩, .regular ⟨.polynomial 40,[548, 42, 3],⟨areaIndex (0,3,5),true,(101319/250000)⟩⟩,
   .regular ⟨.polynomial 41,[546, 15, 41],⟨areaIndex (0,4,7),true,(150111/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 540, 11],⟨areaIndex (1,2,3),true,(12149/31250)⟩⟩,
   .regular ⟨.polynomial 43,[14, 37, 532],⟨areaIndex (1,2,4),true,(444021/1000000)⟩⟩, .regular ⟨.polynomial 62,[40, 8, 7],⟨areaIndex (1,3,5),true,(438577/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 20, 522],⟨areaIndex (1,5,7),true,(92767/250000)⟩⟩, .regular ⟨.polynomial 45,[528, 11, 522],⟨areaIndex (3,8,9),true,(79091/250000)⟩⟩,
   .regular ⟨.polynomial 59,[47, 24, 523],⟨areaIndex (4,8,9),true,(295309/1000000)⟩⟩, .regular ⟨.polynomial 4,[565, 49, 10, 548, 515],⟨areaIndex (0,2,9),true,(97549/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 32, 53, 538, 514],⟨areaIndex (0,2,7),true,(127743/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 33, 32, 539, 515],⟨areaIndex (1,2,7),true,(5761/31250)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(5761/31250)⟩, ⟨areaIndex (0,2,7),true,(127743/500000)⟩, ⟨areaIndex (0,2,9),true,(97549/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(295309/1000000)⟩, ⟨areaIndex (3,8,9),true,(79091/250000)⟩, ⟨areaIndex (1,5,7),true,(92767/250000)⟩,
   ⟨areaIndex (1,3,5),true,(438577/1000000)⟩, ⟨areaIndex (1,2,4),true,(444021/1000000)⟩, ⟨areaIndex (1,2,3),true,(12149/31250)⟩,
   ⟨areaIndex (0,4,7),true,(150111/500000)⟩, ⟨areaIndex (0,3,5),true,(101319/250000)⟩, ⟨areaIndex (2,4,5),true,(347201/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 9,[9, 52, 12, 540, 526],⟨areaIndex (4,7,9),true,(107759/1000000)⟩⟩, .regular ⟨.polynomial 47,[567, 544, 11, 34, 518],⟨areaIndex (0,2,5),true,(224271/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 530, 7, 539, 32],⟨areaIndex (1,5,8),true,(76021/500000)⟩⟩, .regular ⟨.polynomial 49,[562, 46, 559, 17, 20],⟨areaIndex (0,5,8),true,(134927/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[563, 7, 560, 8, 21],⟨areaIndex (0,8,9),true,(103949/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 539, 17, 547, 527],⟨areaIndex (2,4,9),true,(95709/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[533, 184, 9, 54, 5, 565, 528],⟨areaIndex (4,7,8),true,(23639/250000)⟩⟩, .regular ⟨.polynomial 50,[15, 563, 551, 470, 14, 566, 34],⟨areaIndex (1,3,4),true,(4437/25000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 33, 42, 564, 548, 4, 26],⟨areaIndex (0,2,8),true,(29083/125000)⟩⟩, .regular ⟨.polynomial 17,[576, 549, 558, 22, 33, 553, 527],⟨areaIndex (0,3,7),true,(15147/125000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 550, 15, 554, 559, 21, 528],⟨areaIndex (3,5,7),true,(192439/1000000)⟩⟩, .regular ⟨.polynomial 51,[37, 5, 538, 18, 55, 551, 52],⟨areaIndex (1,7,9),true,(63789/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(63789/500000)⟩, ⟨areaIndex (3,5,7),true,(192439/1000000)⟩, ⟨areaIndex (0,3,7),true,(15147/125000)⟩,
   ⟨areaIndex (0,2,8),true,(29083/125000)⟩, ⟨areaIndex (1,3,4),true,(4437/25000)⟩, ⟨areaIndex (4,7,8),true,(23639/250000)⟩,
   ⟨areaIndex (2,4,9),true,(95709/1000000)⟩, ⟨areaIndex (0,8,9),true,(103949/500000)⟩, ⟨areaIndex (0,5,8),true,(134927/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(76021/500000)⟩, ⟨areaIndex (0,2,5),true,(224271/1000000)⟩, ⟨areaIndex (4,7,9),true,(107759/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 52,[4, 46, 547, 45, 561, 23, 491],⟨areaIndex (1,4,7),true,(166747/1000000)⟩⟩, .regular ⟨.polynomial 19,[26, 541, 553, 9, 22, 550, 44],⟨areaIndex (4,5,8),true,(219621/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 541, 8, 39, 16, 7, 534],⟨areaIndex (2,7,8),true,(98613/1000000)⟩⟩, .regular ⟨.polynomial 54,[193, 542, 571, 31, 574, 14, 32],⟨areaIndex (0,7,9),true,(185543/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 39, 35],⟨areaIndex (0,3,4),false,(290041/500000)⟩⟩, .regular ⟨.polynomial 67,[576, 13, 31],⟨areaIndex (0,3,5),true,(405311/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 2, 34],⟨areaIndex (0,3,9),true,(437083/1000000)⟩⟩, .regular ⟨.polynomial 56,[575, 44, 12],⟨areaIndex (0,4,7),true,(150113/500000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 45, 548],⟨areaIndex (0,5,7),true,(340597/1000000)⟩⟩, .regular ⟨.polynomial 24,[21, 570, 41],⟨areaIndex (1,2,3),true,(77759/200000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 9, 562],⟨areaIndex (1,2,4),true,(444099/1000000)⟩⟩, .regular ⟨.polynomial 69,[572, 44, 42],⟨areaIndex (1,3,4),false,(32829/62500)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(32829/62500)⟩, ⟨areaIndex (1,2,4),true,(444099/1000000)⟩, ⟨areaIndex (1,2,3),true,(77759/200000)⟩,
   ⟨areaIndex (0,5,7),true,(340597/1000000)⟩, ⟨areaIndex (0,4,7),true,(150113/500000)⟩, ⟨areaIndex (0,3,9),true,(437083/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(405311/1000000)⟩, ⟨areaIndex (0,3,4),false,(290041/500000)⟩, ⟨areaIndex (0,7,9),true,(185543/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(98613/1000000)⟩, ⟨areaIndex (4,5,8),true,(219621/1000000)⟩, ⟨areaIndex (1,4,7),true,(166747/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 57,[573, 12, 40],⟨areaIndex (1,3,9),true,(175471/500000)⟩⟩, .regular ⟨.polynomial 58,[22, 51, 553],⟨areaIndex (1,5,7),true,(371089/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[566, 11, 19],⟨areaIndex (2,4,8),true,(286169/1000000)⟩⟩, .regular ⟨.polynomial 30,[564, 12, 555],⟨areaIndex (2,5,7),true,(284613/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(77759/200000)⟩⟩, .regular ⟨.polynomial 36,[40],⟨areaIndex (2,3,4),false,(152799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[556, 570, 10, 31, 28, 546],⟨areaIndex (2,5,7),false,(464693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[557, 571, 11, 32, 589, 42],⟨areaIndex (4,5,7),true,(246293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[15, 223, 588, 591, 600, 10, 9],⟨areaIndex (1,2,8),true,(196711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[552, 53, 582, 33, 496, 24, 592],⟨areaIndex (0,7,8),true,(112673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[550, 2, 6, 574, 11, 5],⟨areaIndex (1,2,7),true,(18439/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 563, 20, 572, 6, 9],⟨areaIndex (1,5,8),true,(152077/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(152077/1000000)⟩, ⟨areaIndex (1,2,7),true,(18439/100000)⟩, ⟨areaIndex (0,7,8),true,(112673/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(196711/1000000)⟩, ⟨areaIndex (4,5,7),true,(246293/1000000)⟩, ⟨areaIndex (2,5,7),false,(464693/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(152799/500000)⟩, ⟨areaIndex (1,2,5),true,(77759/200000)⟩, ⟨areaIndex (2,5,7),true,(284613/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(286169/1000000)⟩, ⟨areaIndex (1,5,7),true,(371089/1000000)⟩, ⟨areaIndex (1,3,9),true,(175471/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(405311/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(15147/125000)⟩,
   ⟨areaIndex (0,3,9),true,(437083/1000000)⟩, ⟨areaIndex (0,4,9),true,(17813/25000)⟩, ⟨areaIndex (0,5,7),true,(340597/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(134927/1000000)⟩, ⟨areaIndex (0,7,8),true,(112673/1000000)⟩, ⟨areaIndex (0,7,9),true,(185543/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(103949/500000)⟩, ⟨areaIndex (1,2,3),true,(77759/200000)⟩, ⟨areaIndex (1,2,4),true,(444099/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(18439/100000)⟩, ⟨areaIndex (1,2,8),true,(196711/1000000)⟩, ⟨areaIndex (1,3,4),false,(32829/62500)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(175471/500000)⟩, ⟨areaIndex (1,5,7),true,(371089/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(152077/1000000)⟩, ⟨areaIndex (2,3,4),false,(152799/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347201/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(286169/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(192439/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(79091/250000)⟩,
   ⟨areaIndex (4,5,8),true,(219621/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmpStage0
