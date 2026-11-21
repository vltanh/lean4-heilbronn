module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmmmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(320943/500000)), ((21139/200000),(201211/500000)), ((271157/500000),(881577/1000000)), ((813863/1000000),(907/1000)), ((168257/1000000),(369947/500000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((7961/15625),(428029/500000)), ((146527/500000),(589839/1000000)), ((217029/1000000),(632779/1000000)), ((146527/500000),(143329/200000)), ((71/100),(1)), ((119863/1000000),(213/1000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (2,3,5),false,(474782399/500000000)⟩, ⟨areaIndex (1,4,9),false,(443403065497/500000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(143946240153/250000000000)⟩, ⟨areaIndex (0,2,3),false,(437802202389/500000000000)⟩, ⟨areaIndex (0,1,3),false,(187143426527/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(600863/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(813863/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(813863/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(171977/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(40489435521/250000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(56596934503/500000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (186137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474782399/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (443403065497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (143946240153/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (437802202389/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (187143426527/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (600863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (171977/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (40489435521/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (56596934503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 2 3 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 1 4 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 0 1 4 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 0 2 3 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,3,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,7,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,3) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,4,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 3 0 7 8 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 7 8 0 1 2 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 9],⟨areaIndex (1,7,8),false,(286957/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 43, 35],⟨areaIndex (3,8,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 30, 13],⟨areaIndex (1,8,9),false,(514807/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 27, 21],⟨areaIndex (3,5,7),false,(115513/200000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 48, 52, 51, 12],⟨areaIndex (0,2,5),true,(21517/200000)⟩⟩, .regular ⟨.polynomial 5,[56, 46, 55, 51, 12],⟨areaIndex (0,1,9),true,(6459/62500)⟩⟩,
   .regular ⟨.polynomial 6,[48, 41, 47, 42, 12],⟨areaIndex (0,8,9),true,(25423/200000)⟩⟩, .regular ⟨.polynomial 7,[58, 38, 55, 40, 15],⟨areaIndex (1,2,5),true,(135773/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 31, 55, 40, 11],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 9,[56, 27, 4, 33, 10],⟨areaIndex (0,2,7),true,(214447/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 28, 2, 34, 11],⟨areaIndex (1,2,7),true,(95273/1000000)⟩⟩, .regular ⟨.polynomial 11,[56, 35, 54, 37, 18],⟨areaIndex (3,4,7),true,(106101/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(106101/1000000)⟩, ⟨areaIndex (1,2,7),true,(95273/1000000)⟩, ⟨areaIndex (0,2,7),true,(214447/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (1,2,5),true,(135773/1000000)⟩, ⟨areaIndex (0,8,9),true,(25423/200000)⟩,
   ⟨areaIndex (0,1,9),true,(6459/62500)⟩, ⟨areaIndex (0,2,5),true,(21517/200000)⟩, ⟨areaIndex (3,5,7),false,(115513/200000)⟩,
   ⟨areaIndex (1,8,9),false,(514807/1000000)⟩, ⟨areaIndex (3,8,9),false,(601137/1000000)⟩, ⟨areaIndex (1,7,8),false,(286957/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 36, 55, 37, 19],⟨areaIndex (3,5,7),true,(34699/125000)⟩⟩, .regular ⟨.polynomial 13,[56, 36, 54, 37, 20],⟨areaIndex (3,7,9),true,(6459/62500)⟩⟩,
   .regular ⟨.polynomial 14,[63, 25, 53, 42, 16],⟨areaIndex (0,4,8),true,(13549/125000)⟩⟩, .regular ⟨.polynomial 15,[56, 24, 8, 1, 13],⟨areaIndex (0,7,9),true,(129219/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 52, 34, 58, 40, 53, 12],⟨areaIndex (0,2,8),true,(47737/250000)⟩⟩, .regular ⟨.polynomial 17,[45, 32, 28, 48, 14, 17, 19],⟨areaIndex (3,5,8),true,(3297/15625)⟩⟩,
   .regular ⟨.polynomial 18,[67, 27, 45, 54, 12, 31, 22],⟨areaIndex (1,7,8),true,(24053/250000)⟩⟩, .regular ⟨.polynomial 19,[66, 28, 42, 55, 10, 33, 24],⟨areaIndex (2,7,8),true,(26361/250000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 3, 62],⟨areaIndex (2,3,8),false,(591657/1000000)⟩⟩, .regular ⟨.polynomial 21,[26, 5, 7],⟨areaIndex (0,3,7),false,(277287/500000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 58, 35],⟨areaIndex (0,4,7),true,(36799/125000)⟩⟩, .regular ⟨.polynomial 23,[12, 53, 47],⟨areaIndex (1,2,3),true,(281273/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(281273/1000000)⟩, ⟨areaIndex (0,4,7),true,(36799/125000)⟩, ⟨areaIndex (0,3,7),false,(277287/500000)⟩,
   ⟨areaIndex (2,3,8),false,(591657/1000000)⟩, ⟨areaIndex (2,7,8),true,(26361/250000)⟩, ⟨areaIndex (1,7,8),true,(24053/250000)⟩,
   ⟨areaIndex (3,5,8),true,(3297/15625)⟩, ⟨areaIndex (0,2,8),true,(47737/250000)⟩, ⟨areaIndex (0,7,9),true,(129219/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(13549/125000)⟩, ⟨areaIndex (3,7,9),true,(6459/62500)⟩, ⟨areaIndex (3,5,7),true,(34699/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48, 45, 12],⟨areaIndex (2,3,4),true,(292101/1000000)⟩⟩, .regular ⟨.polynomial 25,[26, 49, 12],⟨areaIndex (2,5,7),false,(578973/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 6, 40],⟨areaIndex (2,3,8),true,(72861/250000)⟩⟩, .regular ⟨.polynomial 27,[44, 7, 37],⟨areaIndex (2,5,7),true,(72861/250000)⟩⟩,
   .regular ⟨.polynomial 28,[42, 14, 37],⟨areaIndex (3,8,9),true,(4521/15625)⟩⟩, .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [67, 3] ⟨areaIndex (0,2,5),true,(60549/500000)⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(281273/1000000)⟩⟩, .regular ⟨.polynomial 31,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[39, 56, 75, 22, 77, 7],⟨areaIndex (3,4,7),true,(27569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[40, 6, 75, 16, 73, 55, 49],⟨areaIndex (4,5,8),true,(22551/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[12, 48, 70, 76, 75, 18],⟨areaIndex (0,8,9),true,(2761/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[40, 6, 0, 77, 80, 74],⟨areaIndex (0,4,8),true,(69/625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(69/625)⟩, ⟨areaIndex (0,8,9),true,(2761/20000)⟩, ⟨areaIndex (4,5,8),true,(22551/200000)⟩,
   ⟨areaIndex (3,4,7),true,(27569/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(281273/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(60549/500000)⟩, ⟨areaIndex (3,8,9),true,(4521/15625)⟩, ⟨areaIndex (2,5,7),true,(72861/250000)⟩,
   ⟨areaIndex (2,3,8),true,(72861/250000)⟩, ⟨areaIndex (2,5,7),false,(578973/1000000)⟩, ⟨areaIndex (2,3,4),true,(292101/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[41, 7, 1, 78, 87, 12, 68],⟨areaIndex (1,2,8),true,(126019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[42, 8, 2, 79, 42],⟨areaIndex (3,8,9),false,(556087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[42, 50, 22, 15, 87, 40],⟨areaIndex (1,4,7),false,(650943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 52, 20, 67, 87, 79, 77],⟨areaIndex (0,5,8),true,(119573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[8, 27, 12, 64, 47, 84],⟨areaIndex (0,3,7),false,(97367/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[9, 28, 13, 65, 9],⟨areaIndex (3,5,7),false,(130639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 24, 59, 15, 93, 92, 90],⟨areaIndex (0,1,8),true,(112071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[5, 52, 29, 57, 84, 8],⟨areaIndex (0,7,9),true,(141719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[6, 53, 30, 58, 20, 7, 76],⟨areaIndex (1,2,7),true,(130623/1000000)⟩⟩, .regular ⟨.polynomial 32,[81, 25],⟨areaIndex (0,2,3),true,(352647/500000)⟩⟩,
   .regular ⟨.polynomial 0,[27, 55],⟨areaIndex (1,4,9),true,(348031/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 89, 76],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (1,4,9),true,(348031/500000)⟩, ⟨areaIndex (0,2,3),true,(352647/500000)⟩,
   ⟨areaIndex (1,2,7),true,(130623/1000000)⟩, ⟨areaIndex (0,7,9),true,(141719/1000000)⟩, ⟨areaIndex (0,1,8),true,(112071/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(130639/250000)⟩, ⟨areaIndex (0,3,7),false,(97367/200000)⟩, ⟨areaIndex (0,5,8),true,(119573/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(650943/1000000)⟩, ⟨areaIndex (3,8,9),false,(556087/1000000)⟩, ⟨areaIndex (1,2,8),true,(126019/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[12, 84, 61],⟨areaIndex (0,4,7),true,(741/2500)⟩⟩, .regular ⟨.polynomial 35,[9, 85, 59],⟨areaIndex (0,5,7),true,(305573/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 80, 74],⟨areaIndex (1,2,3),true,(316623/1000000)⟩⟩, .regular ⟨.polynomial 37,[75, 72, 18],⟨areaIndex (2,3,4),true,(74069/250000)⟩⟩,
   .regular ⟨.polynomial 38,[72, 69, 18],⟨areaIndex (2,4,5),true,(59751/200000)⟩⟩, .regular ⟨.polynomial 5,[104, 94, 5, 44, 60],⟨areaIndex (0,1,9),true,(27403/250000)⟩⟩,
   .regular ⟨.polynomial 6,[96, 10, 95, 90, 13],⟨areaIndex (0,8,9),true,(159647/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 27, 25, 79, 23],⟨areaIndex (0,2,7),true,(239047/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[101, 80, 99, 4, 63],⟨areaIndex (3,4,7),true,(55803/500000)⟩⟩, .regular ⟨.polynomial 39,[3, 76, 96, 89, 59],⟨areaIndex (0,2,9),true,(21453/200000)⟩⟩,
   .regular ⟨.polynomial 16,[83, 94, 30, 100, 82, 18, 16],⟨areaIndex (0,2,8),true,(217993/1000000)⟩⟩, .regular ⟨.polynomial 40,[95, 82, 68, 13, 4, 83, 38],⟨areaIndex (0,7,9),true,(75287/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(75287/500000)⟩, ⟨areaIndex (0,2,8),true,(217993/1000000)⟩, ⟨areaIndex (0,2,9),true,(21453/200000)⟩,
   ⟨areaIndex (3,4,7),true,(55803/500000)⟩, ⟨areaIndex (0,2,7),true,(239047/1000000)⟩, ⟨areaIndex (0,8,9),true,(159647/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(27403/250000)⟩, ⟨areaIndex (2,4,5),true,(59751/200000)⟩, ⟨areaIndex (2,3,4),true,(74069/250000)⟩,
   ⟨areaIndex (1,2,3),true,(316623/1000000)⟩, ⟨areaIndex (0,5,7),true,(305573/1000000)⟩, ⟨areaIndex (0,4,7),true,(741/2500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[111, 70, 29, 96, 108, 40, 59],⟨areaIndex (0,2,5),true,(155471/1000000)⟩⟩, .regular ⟨.polynomial 18,[110, 70, 14, 97, 7, 74, 65],⟨areaIndex (1,7,8),true,(24273/250000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 71, 85, 98, 4, 76, 67],⟨areaIndex (2,7,8),true,(106991/1000000)⟩⟩, .regular ⟨.polynomial 20,[70, 4, 105],⟨areaIndex (2,3,8),false,(141153/250000)⟩⟩,
   .regular ⟨.polynomial 24,[88, 85, 7],⟨areaIndex (2,3,4),true,(148803/500000)⟩⟩, .regular ⟨.polynomial 26,[89, 2, 79],⟨areaIndex (2,3,8),true,(292991/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[83, 3, 76],⟨areaIndex (2,5,7),true,(292991/1000000)⟩⟩, .regular ⟨.polynomial 30,[16],⟨areaIndex (1,2,5),true,(316623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[75, 92, 111, 12, 113, 3],⟨areaIndex (3,4,7),true,(11203/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[76, 3, 111, 10, 109, 16, 85],⟨areaIndex (4,5,8),true,(114853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[29, 84, 106, 112, 111, 10],⟨areaIndex (0,8,9),true,(80669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[30, 85, 107, 113, 122, 20, 26],⟨areaIndex (1,2,8),true,(28581/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(28581/200000)⟩, ⟨areaIndex (0,8,9),true,(80669/500000)⟩, ⟨areaIndex (4,5,8),true,(114853/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(11203/100000)⟩, ⟨areaIndex (1,2,5),true,(316623/1000000)⟩, ⟨areaIndex (2,5,7),true,(292991/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(292991/1000000)⟩, ⟨areaIndex (2,3,4),true,(148803/500000)⟩, ⟨areaIndex (2,3,8),false,(141153/250000)⟩,
   ⟨areaIndex (2,7,8),true,(106991/1000000)⟩, ⟨areaIndex (1,7,8),true,(24273/250000)⟩, ⟨areaIndex (0,2,5),true,(155471/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[77, 43, 1, 114, 117, 111],⟨areaIndex (0,4,8),true,(14399/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[78, 44, 2, 115, 78],⟨areaIndex (3,8,9),false,(532799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[78, 86, 14, 25, 123, 76],⟨areaIndex (1,4,7),false,(314713/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 88, 13, 103, 123, 115, 25],⟨areaIndex (0,5,8),true,(15551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[44, 63, 9, 100, 83, 120],⟨areaIndex (0,3,7),false,(485341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[45, 64, 10, 101, 45],⟨areaIndex (3,5,7),false,(521009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[46, 60, 95, 12, 129, 30, 126],⟨areaIndex (0,1,8),true,(114027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[5, 88, 65, 93, 120, 8],⟨areaIndex (0,7,9),true,(152431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[6, 89, 66, 94, 29, 8, 112],⟨areaIndex (1,2,7),true,(141713/1000000)⟩⟩, .regular ⟨.polynomial 32,[117, 18],⟨areaIndex (0,2,3),true,(706841/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 91],⟨areaIndex (1,4,9),true,(348471/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 125, 112],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(300027/1000000)⟩, ⟨areaIndex (1,4,9),true,(348471/500000)⟩, ⟨areaIndex (0,2,3),true,(706841/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(141713/1000000)⟩, ⟨areaIndex (0,7,9),true,(152431/1000000)⟩, ⟨areaIndex (0,1,8),true,(114027/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(521009/1000000)⟩, ⟨areaIndex (0,3,7),false,(485341/1000000)⟩, ⟨areaIndex (0,5,8),true,(15551/125000)⟩,
   ⟨areaIndex (1,4,7),false,(314713/500000)⟩, ⟨areaIndex (3,8,9),false,(532799/1000000)⟩, ⟨areaIndex (0,4,8),true,(14399/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[11, 120, 97],⟨areaIndex (0,4,7),true,(37649/125000)⟩⟩, .regular ⟨.polynomial 35,[9, 121, 95],⟨areaIndex (0,5,7),true,(38801/125000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 116, 110],⟨areaIndex (1,2,3),true,(327713/1000000)⟩⟩, .regular ⟨.polynomial 37,[111, 108, 18],⟨areaIndex (2,3,4),true,(29803/100000)⟩⟩,
   .regular ⟨.polynomial 38,[108, 105, 18],⟨areaIndex (2,4,5),true,(300853/1000000)⟩⟩, .regular ⟨.polynomial 5,[140, 130, 5, 31, 96],⟨areaIndex (0,1,9),true,(22093/200000)⟩⟩,
   .regular ⟨.polynomial 6,[132, 10, 131, 126, 13],⟨areaIndex (0,8,9),true,(162191/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 24, 30, 115, 59],⟨areaIndex (0,2,7),true,(122137/500000)⟩⟩,
   .regular ⟨.polynomial 11,[137, 116, 135, 4, 99],⟨areaIndex (3,4,7),true,(22433/200000)⟩⟩, .regular ⟨.polynomial 39,[3, 112, 132, 125, 95],⟨areaIndex (0,2,9),true,(107533/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[119, 130, 27, 136, 118, 18, 16],⟨areaIndex (0,2,8),true,(10989/50000)⟩⟩, .regular ⟨.polynomial 40,[131, 118, 104, 13, 4, 119, 31],⟨areaIndex (0,7,9),true,(7923/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(7923/50000)⟩, ⟨areaIndex (0,2,8),true,(10989/50000)⟩, ⟨areaIndex (0,2,9),true,(107533/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(22433/200000)⟩, ⟨areaIndex (0,2,7),true,(122137/500000)⟩, ⟨areaIndex (0,8,9),true,(162191/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(22093/200000)⟩, ⟨areaIndex (2,4,5),true,(300853/1000000)⟩, ⟨areaIndex (2,3,4),true,(29803/100000)⟩,
   ⟨areaIndex (1,2,3),true,(327713/1000000)⟩, ⟨areaIndex (0,5,7),true,(38801/125000)⟩, ⟨areaIndex (0,4,7),true,(37649/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 41,[147, 106, 28, 132, 144, 33, 95],⟨areaIndex (0,2,5),true,(167429/1000000)⟩⟩, .regular ⟨.polynomial 18,[146, 106, 14, 133, 7, 110, 101],⟨areaIndex (1,7,8),true,(3891/40000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 107, 121, 134, 4, 112, 103],⟨areaIndex (2,7,8),true,(21441/200000)⟩⟩, .regular ⟨.polynomial 20,[106, 4, 141],⟨areaIndex (2,3,8),false,(22513/40000)⟩⟩,
   .regular ⟨.polynomial 24,[124, 121, 7],⟨areaIndex (2,3,4),true,(59633/200000)⟩⟩, .regular ⟨.polynomial 26,[125, 2, 115],⟨areaIndex (2,3,8),true,(58641/200000)⟩⟩,
   .regular ⟨.polynomial 27,[119, 3, 112],⟨areaIndex (2,5,7),true,(58641/200000)⟩⟩, .regular ⟨.polynomial 30,[16],⟨areaIndex (1,2,5),true,(327713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[111, 128, 147, 12, 149, 3],⟨areaIndex (3,4,7),true,(7013/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[112, 3, 147, 10, 145, 16, 121],⟨areaIndex (4,5,8),true,(28769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[29, 120, 142, 148, 147, 10],⟨areaIndex (0,8,9),true,(81673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[112, 78, 0, 149, 152, 146],⟨areaIndex (0,4,8),true,(23121/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(23121/200000)⟩, ⟨areaIndex (0,8,9),true,(81673/500000)⟩, ⟨areaIndex (4,5,8),true,(28769/250000)⟩,
   ⟨areaIndex (3,4,7),true,(7013/62500)⟩, ⟨areaIndex (1,2,5),true,(327713/1000000)⟩, ⟨areaIndex (2,5,7),true,(58641/200000)⟩,
   ⟨areaIndex (2,3,8),true,(58641/200000)⟩, ⟨areaIndex (2,3,4),true,(59633/200000)⟩, ⟨areaIndex (2,3,8),false,(22513/40000)⟩,
   ⟨areaIndex (2,7,8),true,(21441/200000)⟩, ⟨areaIndex (1,7,8),true,(3891/40000)⟩, ⟨areaIndex (0,2,5),true,(167429/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[112, 120, 12, 23, 157, 110],⟨areaIndex (1,4,7),false,(621481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 122, 11, 137, 157, 149, 23],⟨areaIndex (0,5,8),true,(125533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[78, 97, 7, 134, 117, 154],⟨areaIndex (0,3,7),false,(242567/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[79, 98, 8, 135, 79],⟨areaIndex (3,5,7),false,(104159/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[80, 94, 129, 10, 163, 28, 160],⟨areaIndex (0,1,8),true,(114227/1000000)⟩⟩, .regular ⟨.polynomial 32,[149, 14],⟨areaIndex (0,2,3),true,(141411/200000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 123],⟨areaIndex (1,4,9),true,(5577/8000)⟩⟩, .regular ⟨.polynomial 33,[2, 157, 144],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 152, 129],⟨areaIndex (0,4,7),true,(60321/200000)⟩⟩, .regular ⟨.polynomial 35,[7, 153, 127],⟨areaIndex (0,5,7),true,(311533/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[142, 139, 13],⟨areaIndex (2,3,4),true,(9319/31250)⟩⟩, .regular ⟨.polynomial 38,[139, 136, 13],⟨areaIndex (2,4,5),true,(75269/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(75269/250000)⟩, ⟨areaIndex (2,3,4),true,(9319/31250)⟩, ⟨areaIndex (0,5,7),true,(311533/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(60321/200000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (1,4,9),true,(5577/8000)⟩,
   ⟨areaIndex (0,2,3),true,(141411/200000)⟩, ⟨areaIndex (0,1,8),true,(114227/1000000)⟩, ⟨areaIndex (3,5,7),false,(104159/200000)⟩,
   ⟨areaIndex (0,3,7),false,(242567/500000)⟩, ⟨areaIndex (0,5,8),true,(125533/1000000)⟩, ⟨areaIndex (1,4,7),false,(621481/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[171, 161, 4, 26, 127],⟨areaIndex (0,1,9),true,(55291/500000)⟩⟩, .regular ⟨.polynomial 6,[163, 25, 162, 157, 10],⟨areaIndex (0,8,9),true,(20427/125000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 19, 25, 146, 90],⟨areaIndex (0,2,7),true,(30717/125000)⟩⟩, .regular ⟨.polynomial 11,[168, 147, 166, 4, 130],⟨areaIndex (3,4,7),true,(56111/500000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 143, 163, 156, 126],⟨areaIndex (0,2,9),true,(10757/100000)⟩⟩, .regular ⟨.polynomial 16,[150, 161, 22, 167, 149, 15, 13],⟨areaIndex (0,2,8),true,(220109/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[162, 149, 135, 12, 4, 150, 26],⟨areaIndex (0,7,9),true,(159201/1000000)⟩⟩, .regular ⟨.polynomial 41,[178, 137, 23, 163, 175, 28, 126],⟨areaIndex (0,2,5),true,(171093/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[177, 137, 13, 164, 7, 141, 132],⟨areaIndex (1,7,8),true,(97307/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 138, 152, 165, 4, 143, 134],⟨areaIndex (2,7,8),true,(21447/200000)⟩⟩,
   .regular ⟨.polynomial 20,[137, 4, 172],⟨areaIndex (2,3,8),false,(8789/15625)⟩⟩, .regular ⟨.polynomial 24,[155, 152, 7],⟨areaIndex (2,3,4),true,(149111/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(149111/500000)⟩, ⟨areaIndex (2,3,8),false,(8789/15625)⟩, ⟨areaIndex (2,7,8),true,(21447/200000)⟩,
   ⟨areaIndex (1,7,8),true,(97307/1000000)⟩, ⟨areaIndex (0,2,5),true,(171093/1000000)⟩, ⟨areaIndex (0,7,9),true,(159201/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(220109/1000000)⟩, ⟨areaIndex (0,2,9),true,(10757/100000)⟩, ⟨areaIndex (3,4,7),true,(56111/500000)⟩,
   ⟨areaIndex (0,2,7),true,(30717/125000)⟩, ⟨areaIndex (0,8,9),true,(20427/125000)⟩, ⟨areaIndex (0,1,9),true,(55291/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[156, 2, 146],⟨areaIndex (2,3,8),true,(58647/200000)⟩⟩, .regular ⟨.polynomial 27,[150, 3, 143],⟨areaIndex (2,5,7),true,(58647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[141, 158, 177, 11, 179, 2],⟨areaIndex (3,4,7),true,(56113/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[142, 2, 177, 9, 175, 15, 151],⟨areaIndex (4,5,8),true,(1151/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[25, 150, 172, 178, 177, 9],⟨areaIndex (0,8,9),true,(81779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[142, 108, 0, 179, 182, 176],⟨areaIndex (0,4,8),true,(1807/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[142, 150, 11, 21, 187, 140],⟨areaIndex (1,4,7),false,(310367/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 152, 10, 167, 187, 179, 21],⟨areaIndex (0,5,8),true,(125741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[108, 127, 6, 164, 147, 184],⟨areaIndex (0,3,7),false,(242553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[109, 128, 7, 165, 109],⟨areaIndex (3,5,7),false,(104153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[110, 124, 159, 9, 193, 26, 190],⟨areaIndex (0,1,8),true,(14281/125000)⟩⟩, .regular ⟨.polynomial 32,[179, 13],⟨areaIndex (0,2,3),true,(141417/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(141417/200000)⟩, ⟨areaIndex (0,1,8),true,(14281/125000)⟩, ⟨areaIndex (3,5,7),false,(104153/200000)⟩,
   ⟨areaIndex (0,3,7),false,(242553/500000)⟩, ⟨areaIndex (0,5,8),true,(125741/1000000)⟩, ⟨areaIndex (1,4,7),false,(310367/500000)⟩,
   ⟨areaIndex (0,4,8),true,(1807/15625)⟩, ⟨areaIndex (0,8,9),true,(81779/500000)⟩, ⟨areaIndex (4,5,8),true,(1151/10000)⟩,
   ⟨areaIndex (3,4,7),true,(56113/500000)⟩, ⟨areaIndex (2,5,7),true,(58647/200000)⟩, ⟨areaIndex (2,3,8),true,(58647/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 0,[15, 153],⟨areaIndex (1,4,9),true,(697157/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 187, 174],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 182, 159],⟨areaIndex (0,4,7),true,(18853/62500)⟩⟩, .regular ⟨.polynomial 35,[7, 183, 157],⟨areaIndex (0,5,7),true,(311741/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[172, 169, 13],⟨areaIndex (2,3,4),true,(149113/500000)⟩⟩, .regular ⟨.polynomial 38,[169, 166, 13],⟨areaIndex (2,4,5),true,(3011/10000)⟩⟩,
   .regular ⟨.polynomial 5,[201, 191, 4, 25, 157],⟨areaIndex (0,1,9),true,(110597/1000000)⟩⟩, .regular ⟨.polynomial 6,[193, 24, 192, 187, 10],⟨areaIndex (0,8,9),true,(163567/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 18, 24, 176, 120],⟨areaIndex (0,2,7),true,(49229/200000)⟩⟩, .regular ⟨.polynomial 11,[198, 177, 196, 4, 160],⟨areaIndex (3,4,7),true,(112227/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 173, 193, 186, 156],⟨areaIndex (0,2,9),true,(4303/40000)⟩⟩, .regular ⟨.polynomial 16,[180, 191, 21, 197, 179, 15, 13],⟨areaIndex (0,2,8),true,(55041/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(55041/250000)⟩, ⟨areaIndex (0,2,9),true,(4303/40000)⟩, ⟨areaIndex (3,4,7),true,(112227/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(49229/200000)⟩, ⟨areaIndex (0,8,9),true,(163567/1000000)⟩, ⟨areaIndex (0,1,9),true,(110597/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(3011/10000)⟩, ⟨areaIndex (2,3,4),true,(149113/500000)⟩, ⟨areaIndex (0,5,7),true,(311741/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(18853/62500)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (1,4,9),true,(697157/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[192, 179, 165, 12, 4, 180, 25],⟨areaIndex (0,7,9),true,(39831/250000)⟩⟩, .regular ⟨.polynomial 18,[206, 166, 12, 193, 6, 170, 161],⟨areaIndex (1,7,8),true,(3041/31250)⟩⟩,
   .regular ⟨.polynomial 19,[14, 167, 181, 194, 3, 172, 163],⟨areaIndex (2,7,8),true,(107239/1000000)⟩⟩, .regular ⟨.polynomial 20,[166, 3, 201],⟨areaIndex (2,3,8),false,(562441/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[184, 181, 6],⟨areaIndex (2,3,4),true,(298227/1000000)⟩⟩, .regular ⟨.polynomial 26,[185, 2, 175],⟨areaIndex (2,3,8),true,(293239/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[179, 3, 172],⟨areaIndex (2,5,7),true,(293239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[170, 187, 206, 10, 208, 2],⟨areaIndex (3,4,7),true,(28057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[171, 2, 206, 8, 204, 14, 180],⟨areaIndex (4,5,8),true,(57551/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[24, 179, 201, 207, 206, 8],⟨areaIndex (0,8,9),true,(163591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[171, 137, 0, 208, 211, 205],⟨areaIndex (0,4,8),true,(23131/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[171, 179, 10, 20, 216, 169],⟨areaIndex (1,4,7),false,(62061/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(62061/100000)⟩, ⟨areaIndex (0,4,8),true,(23131/200000)⟩, ⟨areaIndex (0,8,9),true,(163591/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(57551/500000)⟩, ⟨areaIndex (3,4,7),true,(28057/250000)⟩, ⟨areaIndex (2,5,7),true,(293239/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(293239/1000000)⟩, ⟨areaIndex (2,3,4),true,(298227/1000000)⟩, ⟨areaIndex (2,3,8),false,(562441/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(107239/1000000)⟩, ⟨areaIndex (1,7,8),true,(3041/31250)⟩, ⟨areaIndex (0,7,9),true,(39831/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 181, 10, 196, 216, 208, 20],⟨areaIndex (0,5,8),true,(62889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[137, 156, 6, 193, 176, 213],⟨areaIndex (0,3,7),false,(242551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[138, 157, 7, 194, 138],⟨areaIndex (3,5,7),false,(520761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[139, 153, 188, 9, 222, 25, 219],⟨areaIndex (0,1,8),true,(457/4000)⟩⟩,
   .regular ⟨.polynomial 32,[208, 13],⟨areaIndex (0,2,3),true,(707089/1000000)⟩⟩, .regular ⟨.polynomial 0,[15, 182],⟨areaIndex (1,4,9),true,(348581/500000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 216, 203],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩, .regular ⟨.polynomial 34,[8, 211, 188],⟨areaIndex (0,4,7),true,(60331/200000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 212, 186],⟨areaIndex (0,5,7),true,(155889/500000)⟩⟩, .regular ⟨.polynomial 37,[201, 198, 13],⟨areaIndex (2,3,4),true,(74557/250000)⟩⟩,
   .regular ⟨.polynomial 38,[198, 195, 13],⟨areaIndex (2,4,5),true,(150551/500000)⟩⟩, .regular ⟨.polynomial 5,[230, 220, 4, 24, 186],⟨areaIndex (0,1,9),true,(110599/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(110599/1000000)⟩, ⟨areaIndex (2,4,5),true,(150551/500000)⟩, ⟨areaIndex (2,3,4),true,(74557/250000)⟩,
   ⟨areaIndex (0,5,7),true,(155889/500000)⟩, ⟨areaIndex (0,4,7),true,(60331/200000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩,
   ⟨areaIndex (1,4,9),true,(348581/500000)⟩, ⟨areaIndex (0,2,3),true,(707089/1000000)⟩, ⟨areaIndex (0,1,8),true,(457/4000)⟩,
   ⟨areaIndex (3,5,7),false,(520761/1000000)⟩, ⟨areaIndex (0,3,7),false,(242551/500000)⟩, ⟨areaIndex (0,5,8),true,(62889/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 6,[222, 23, 221, 216, 10],⟨areaIndex (0,8,9),true,(20449/125000)⟩⟩, .regular ⟨.polynomial 39,[1, 200, 220, 213, 183],⟨areaIndex (0,2,9),true,(13447/125000)⟩⟩,
   .regular ⟨.polynomial 16,[207, 218, 19, 224, 206, 13, 11],⟨areaIndex (0,2,8),true,(220173/1000000)⟩⟩, .regular ⟨.polynomial 40,[219, 206, 192, 10, 2, 207, 23],⟨areaIndex (0,7,9),true,(31869/200000)⟩⟩,
   .regular ⟨.polynomial 18,[233, 193, 10, 220, 4, 197, 188],⟨areaIndex (1,7,8),true,(97313/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 194, 208, 221, 3, 199, 190],⟨areaIndex (2,7,8),true,(2681/25000)⟩⟩,
   .regular ⟨.polynomial 20,[193, 3, 228],⟨areaIndex (2,3,8),false,(8788/15625)⟩⟩, .regular ⟨.polynomial 26,[211, 1, 201],⟨areaIndex (2,3,8),true,(7331/25000)⟩⟩,
   .regular ⟨.polynomial 27,[205, 2, 198],⟨areaIndex (2,5,7),true,(7331/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[196, 1, 231, 6, 229, 10, 205],⟨areaIndex (4,5,8),true,(115103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[20, 204, 226, 232, 231, 6],⟨areaIndex (0,8,9),true,(40899/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[196, 162, 0, 233, 236, 230],⟨areaIndex (0,4,8),true,(14457/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(14457/125000)⟩, ⟨areaIndex (0,8,9),true,(40899/250000)⟩, ⟨areaIndex (4,5,8),true,(115103/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7331/25000)⟩, ⟨areaIndex (2,3,8),true,(7331/25000)⟩, ⟨areaIndex (2,3,8),false,(8788/15625)⟩,
   ⟨areaIndex (2,7,8),true,(2681/25000)⟩, ⟨areaIndex (1,7,8),true,(97313/1000000)⟩, ⟨areaIndex (0,7,9),true,(31869/200000)⟩,
   ⟨areaIndex (0,2,8),true,(220173/1000000)⟩, ⟨areaIndex (0,2,9),true,(13447/125000)⟩, ⟨areaIndex (0,8,9),true,(20449/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[196, 204, 8, 16, 241, 194],⟨areaIndex (1,4,7),false,(620589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 206, 8, 221, 241, 233, 16],⟨areaIndex (0,5,8),true,(25157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[162, 181, 5, 218, 201, 238],⟨areaIndex (0,3,7),false,(485101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[163, 182, 6, 219, 163],⟨areaIndex (3,5,7),false,(13019/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[164, 178, 213, 8, 164],⟨areaIndex (3,5,8),false,(13019/25000)⟩⟩, .regular ⟨.polynomial 32,[233, 11],⟨areaIndex (0,2,3),true,(70709/100000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 207],⟨areaIndex (1,4,9),true,(697163/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 235, 212],⟨areaIndex (0,4,7),true,(37707/125000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 236, 210],⟨areaIndex (0,5,7),true,(62357/200000)⟩⟩, .regular ⟨.polynomial 38,[221, 218, 11],⟨areaIndex (2,4,5),true,(301103/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[244, 18, 243, 238, 7],⟨areaIndex (0,8,9),true,(163597/1000000)⟩⟩, .regular ⟨.polynomial 40,[239, 226, 212, 5, 0, 227, 16],⟨areaIndex (0,7,9),true,(39837/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(39837/250000)⟩, ⟨areaIndex (0,8,9),true,(163597/1000000)⟩, ⟨areaIndex (2,4,5),true,(301103/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(62357/200000)⟩, ⟨areaIndex (0,4,7),true,(37707/125000)⟩, ⟨areaIndex (1,4,9),true,(697163/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(70709/100000)⟩, ⟨areaIndex (3,5,8),false,(13019/25000)⟩, ⟨areaIndex (3,5,7),false,(13019/25000)⟩,
   ⟨areaIndex (0,3,7),false,(485101/1000000)⟩, ⟨areaIndex (0,5,8),true,(25157/200000)⟩, ⟨areaIndex (1,4,7),false,(620589/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[2],⟨areaIndex (2,3,4),false,(698897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[209, 217, 1, 5, 254, 207],⟨areaIndex (1,4,7),false,(310293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 219, 21, 234, 254, 246, 5],⟨areaIndex (0,5,8),true,(62893/500000)⟩⟩, .regular ⟨.polynomial 35,[0, 243, 217],⟨areaIndex (0,5,7),true,(155893/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(155893/500000)⟩, ⟨areaIndex (0,5,8),true,(62893/500000)⟩, ⟨areaIndex (1,4,7),false,(310293/500000)⟩,
   ⟨areaIndex (2,3,4),false,(698897/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,7),true,(155893/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(697163/1000000)⟩, ⟨areaIndex (2,3,4),true,(74557/250000)⟩, ⟨areaIndex (2,3,4),false,(698897/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(7331/25000)⟩,
   ⟨areaIndex (3,5,7),false,(13019/25000)⟩, ⟨areaIndex (3,5,8),false,(13019/25000)⟩, ⟨areaIndex (3,8,9),true,(4521/15625)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmpStage0
