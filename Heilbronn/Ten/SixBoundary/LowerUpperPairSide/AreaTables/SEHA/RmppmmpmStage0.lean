module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(30869/50000)), ((21139/200000),(201211/500000)), ((238139/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(88007/100000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((460459/1000000),(881851/1000000)), ((193481/1000000),(683183/1000000)), ((21133/200000),(126199/200000)), ((331203/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(116797/200000))]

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
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(365479016437/500000000000)⟩, ⟨areaIndex (2,4,9),false,(61674029877/100000000000)⟩, ⟨areaIndex (2,4,5),false,(880663666073/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(477853073/500000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(77458216959/100000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(43635116537/50000000000)⟩, ⟨areaIndex (0,1,3),false,(18348236491/25000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(25107430433/250000000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(9448511971/25000000000)⟩,
   ⟨areaIndex (0,2,3),true,(87857102761/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (365479016437/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (61674029877/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880663666073/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (477853073/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (77458216959/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43635116537/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (18348236491/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (25107430433/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (9448511971/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (87857102761/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (4,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 4 5 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 7 9 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (4,5,7,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (1,2,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,5,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (4,8,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 7 2 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 8 0 1 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,4,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 5 0 1 4 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 5 0 3 4 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 18, 15],⟨areaIndex (4,5,9),true,(286429/1000000)⟩⟩, .regular ⟨.polynomial 1,[53, 37, 50, 39, 14],⟨areaIndex (1,2,5),true,(2243/20000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 29, 48, 32, 5],⟨areaIndex (0,2,7),true,(55821/500000)⟩⟩, .regular ⟨.polynomial 3,[41, 27, 39, 35, 6],⟨areaIndex (1,3,4),true,(204077/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 34, 39, 35, 10],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 5,[52, 29, 48, 37, 7],⟨areaIndex (0,3,4),true,(1283/10000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 23, 48, 34, 13],⟨areaIndex (2,4,8),true,(74643/500000)⟩⟩, .regular ⟨.polynomial 7,[38, 23, 33, 2, 7],⟨areaIndex (3,5,8),true,(110463/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 4, 26, 44, 7, 43, 13],⟨areaIndex (4,5,7),true,(144871/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 24, 45, 34, 7, 30, 12],⟨areaIndex (1,7,9),true,(48519/500000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 36, 29],⟨areaIndex (2,4,5),true,(167643/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 29, 26],⟨areaIndex (4,5,9),true,(330871/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(330871/1000000)⟩, ⟨areaIndex (2,4,5),true,(167643/500000)⟩, ⟨areaIndex (1,7,9),true,(48519/500000)⟩,
   ⟨areaIndex (4,5,7),true,(144871/1000000)⟩, ⟨areaIndex (3,5,8),true,(110463/1000000)⟩, ⟨areaIndex (2,4,8),true,(74643/500000)⟩,
   ⟨areaIndex (0,3,4),true,(1283/10000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,3,4),true,(204077/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(55821/500000)⟩, ⟨areaIndex (1,2,5),true,(2243/20000)⟩, ⟨areaIndex (4,5,9),true,(286429/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (2,5,9),false,(669129/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[36],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 15,[39],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[54],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 17,[60],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 19,[8],⟨areaIndex (2,3,4),false,(332357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[32, 50, 64, 17, 31, 30],⟨areaIndex (0,5,7),false,(387619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[30, 42, 60, 65, 73, 59, 58],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[30, 41, 63, 64, 70, 54, 53],⟨areaIndex (2,3,8),true,(168761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[31, 42, 64, 65, 20, 52, 50],⟨areaIndex (2,7,8),true,(11757/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(11757/100000)⟩, ⟨areaIndex (2,3,8),true,(168761/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (0,5,7),false,(387619/500000)⟩, ⟨areaIndex (2,3,4),false,(332357/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(669129/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[32, 43, 65, 66, 68, 47, 19],⟨areaIndex (3,7,8),true,(102751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 41, 65, 66, 19, 49, 48],⟨areaIndex (3,4,8),true,(48617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[32, 56, 61, 4, 60, 15, 50],⟨areaIndex (4,5,7),true,(18799/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[32, 48, 17, 62, 60, 1, 44],⟨areaIndex (4,7,8),true,(29539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 51, 57, 58, 11, 64, 62],⟨areaIndex (1,5,7),true,(324759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 24, 56, 59, 81, 80, 78],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 22, 56, 7, 82, 81, 79],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[32, 49, 56, 60, 18, 17],⟨areaIndex (2,5,7),false,(604457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 48, 8, 58, 64, 56, 55],⟨areaIndex (3,4,8),true,(121617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[17, 48, 54, 28, 71, 16, 70],⟨areaIndex (1,2,7),true,(136951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[19, 49, 52, 7, 81, 16, 79],⟨areaIndex (0,2,7),true,(148641/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 51],⟨areaIndex (2,3,5),true,(702601/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(702601/1000000)⟩, ⟨areaIndex (0,2,7),true,(148641/1000000)⟩, ⟨areaIndex (1,2,7),true,(136951/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(121617/1000000)⟩, ⟨areaIndex (2,5,7),false,(604457/1000000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(11707/100000)⟩, ⟨areaIndex (1,5,7),true,(324759/1000000)⟩, ⟨areaIndex (4,7,8),true,(29539/250000)⟩,
   ⟨areaIndex (4,5,7),true,(18799/125000)⟩, ⟨areaIndex (3,4,8),true,(48617/500000)⟩, ⟨areaIndex (3,7,8),true,(102751/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[2, 71, 66],⟨areaIndex (1,2,3),true,(322951/1000000)⟩⟩, .regular ⟨.polynomial 22,[63, 13, 53],⟨areaIndex (2,5,7),true,(30357/100000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 56, 53],⟨areaIndex (4,5,9),true,(42049/125000)⟩⟩, .regular ⟨.polynomial 23,[11, 57, 53],⟨areaIndex (4,8,9),true,(76039/250000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 64, 76, 72, 21],⟨areaIndex (1,3,4),true,(109771/500000)⟩⟩, .regular ⟨.polynomial 4,[77, 71, 76, 5, 47],⟨areaIndex (3,5,7),true,(21921/125000)⟩⟩,
   .regular ⟨.polynomial 5,[89, 66, 85, 74, 29],⟨areaIndex (0,3,4),true,(19589/125000)⟩⟩, .regular ⟨.polynomial 6,[90, 3, 85, 71, 50],⟨areaIndex (2,4,8),true,(20011/125000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 60, 70, 2, 12],⟨areaIndex (3,5,8),true,(135081/1000000)⟩⟩, .regular ⟨.polynomial 8,[60, 4, 63, 81, 6, 80, 50],⟨areaIndex (4,5,7),true,(30703/200000)⟩⟩,
   .regular ⟨.polynomial 24,[78, 17, 70, 12, 35, 81, 27],⟨areaIndex (1,4,7),true,(148319/1000000)⟩⟩, .regular ⟨.polynomial 25,[98, 66, 83, 89, 96, 14, 57],⟨areaIndex (1,4,8),true,(18997/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(18997/200000)⟩, ⟨areaIndex (1,4,7),true,(148319/1000000)⟩, ⟨areaIndex (4,5,7),true,(30703/200000)⟩,
   ⟨areaIndex (3,5,8),true,(135081/1000000)⟩, ⟨areaIndex (2,4,8),true,(20011/125000)⟩, ⟨areaIndex (0,3,4),true,(19589/125000)⟩,
   ⟨areaIndex (3,5,7),true,(21921/125000)⟩, ⟨areaIndex (1,3,4),true,(109771/500000)⟩, ⟨areaIndex (4,8,9),true,(76039/250000)⟩,
   ⟨areaIndex (4,5,9),true,(42049/125000)⟩, ⟨areaIndex (2,5,7),true,(30357/100000)⟩, ⟨areaIndex (1,2,3),true,(322951/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[11, 63, 84, 73, 31, 69, 29],⟨areaIndex (1,7,9),true,(15483/125000)⟩⟩, .regular ⟨.polynomial 10,[5, 75, 68],⟨areaIndex (2,4,5),true,(43261/125000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 68, 65],⟨areaIndex (4,5,9),true,(67903/200000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (2,5,9),false,(132097/200000)⟩⟩,
   .regular ⟨.polynomial 16,[15],⟨areaIndex (1,2,5),true,(322951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[61, 72, 94, 95, 23, 6, 24],⟨areaIndex (1,7,8),true,(72879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[62, 73, 95, 96, 102, 86, 18],⟨areaIndex (2,3,8),true,(67711/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[63, 74, 96, 97, 20, 84, 17],⟨areaIndex (2,7,8),true,(62481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[64, 75, 97, 98, 100, 79, 14],⟨areaIndex (3,7,8),true,(102889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[62, 78, 8, 92, 9, 24, 17],⟨areaIndex (4,7,8),true,(25461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[62, 76, 9, 11, 5, 45, 6],⟨areaIndex (2,5,7),false,(299473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[40, 17, 21, 89, 111, 110, 108],⟨areaIndex (0,1,7),true,(11919/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(11919/100000)⟩, ⟨areaIndex (2,5,7),false,(299473/500000)⟩, ⟨areaIndex (4,7,8),true,(25461/200000)⟩,
   ⟨areaIndex (3,7,8),true,(102889/1000000)⟩, ⟨areaIndex (2,7,8),true,(62481/500000)⟩, ⟨areaIndex (2,3,8),true,(67711/200000)⟩,
   ⟨areaIndex (1,7,8),true,(72879/500000)⟩, ⟨areaIndex (1,2,5),true,(322951/1000000)⟩, ⟨areaIndex (2,5,9),false,(132097/200000)⟩,
   ⟨areaIndex (4,5,9),true,(67903/200000)⟩, ⟨areaIndex (2,4,5),true,(43261/125000)⟩, ⟨areaIndex (1,7,9),true,(15483/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[41, 15, 86, 5, 7, 96],⟨areaIndex (1,5,8),true,(689/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 77, 5, 87, 93, 85, 84],⟨areaIndex (3,4,8),true,(3047/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 78, 6, 88, 26, 20],⟨areaIndex (3,5,8),true,(34081/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[47, 78, 84, 21, 26, 10, 100],⟨areaIndex (1,2,7),true,(147337/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 80],⟨areaIndex (2,3,5),true,(702739/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 100, 95],⟨areaIndex (1,2,3),true,(333337/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 12, 82],⟨areaIndex (1,5,7),true,(174499/500000)⟩⟩, .regular ⟨.polynomial 22,[93, 11, 83],⟨areaIndex (2,5,7),true,(155481/500000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 86, 82],⟨areaIndex (4,8,9),true,(62661/200000)⟩⟩, .regular ⟨.polynomial 2,[117, 1, 51, 99, 50],⟨areaIndex (0,2,7),true,(149093/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 2, 17, 100, 51],⟨areaIndex (1,2,7),true,(147397/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 95, 107, 103, 52],⟨areaIndex (1,3,4),true,(220607/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(220607/1000000)⟩, ⟨areaIndex (1,2,7),true,(147397/1000000)⟩, ⟨areaIndex (0,2,7),true,(149093/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(62661/200000)⟩, ⟨areaIndex (2,5,7),true,(155481/500000)⟩, ⟨areaIndex (1,5,7),true,(174499/500000)⟩,
   ⟨areaIndex (1,2,3),true,(333337/1000000)⟩, ⟨areaIndex (2,3,5),true,(702739/1000000)⟩, ⟨areaIndex (1,2,7),true,(147337/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(34081/250000)⟩, ⟨areaIndex (3,4,8),true,(3047/25000)⟩, ⟨areaIndex (1,5,8),true,(689/6250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[108, 102, 107, 7, 78],⟨areaIndex (3,5,7),true,(87693/500000)⟩⟩, .regular ⟨.polynomial 6,[120, 4, 115, 101, 80],⟨areaIndex (2,4,8),true,(164017/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 11, 110, 100, 55],⟨areaIndex (1,5,8),true,(110683/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 91, 101, 2, 16],⟨areaIndex (3,5,8),true,(34087/250000)⟩⟩,
   .regular ⟨.polynomial 8,[91, 4, 94, 112, 25, 111, 81],⟨areaIndex (4,5,7),true,(38517/250000)⟩⟩, .regular ⟨.polynomial 24,[109, 10, 101, 6, 27, 112, 58],⟨areaIndex (1,4,7),true,(78977/500000)⟩⟩,
   .regular ⟨.polynomial 25,[129, 97, 114, 120, 127, 16, 88],⟨areaIndex (1,4,8),true,(95013/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 94, 115, 104, 26, 100, 60],⟨areaIndex (1,7,9),true,(32359/250000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 115, 110],⟨areaIndex (1,2,3),true,(333397/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 6, 100],⟨areaIndex (1,4,5),true,(37337/125000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 28, 98],⟨areaIndex (1,5,7),true,(349441/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 109, 102],⟨areaIndex (2,4,5),true,(350017/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(350017/1000000)⟩, ⟨areaIndex (1,5,7),true,(349441/1000000)⟩, ⟨areaIndex (1,4,5),true,(37337/125000)⟩,
   ⟨areaIndex (1,2,3),true,(333397/1000000)⟩, ⟨areaIndex (1,7,9),true,(32359/250000)⟩, ⟨areaIndex (1,4,8),true,(95013/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(78977/500000)⟩, ⟨areaIndex (4,5,7),true,(38517/250000)⟩, ⟨areaIndex (3,5,8),true,(34087/250000)⟩,
   ⟨areaIndex (1,5,8),true,(110683/1000000)⟩, ⟨areaIndex (2,4,8),true,(164017/1000000)⟩, ⟨areaIndex (3,5,7),true,(87693/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[7, 102, 99],⟨areaIndex (4,5,9),true,(85017/250000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (2,5,9),false,(164983/250000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (1,2,5),true,(333397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[95, 106, 128, 129, 27, 9, 4],⟨areaIndex (1,7,8),true,(151489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[96, 107, 129, 130, 136, 120, 23],⟨areaIndex (2,3,8),true,(84643/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[97, 108, 130, 131, 19, 118, 21],⟨areaIndex (2,7,8),true,(7869/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[98, 109, 131, 132, 134, 113, 17],⟨areaIndex (3,7,8),true,(102891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[97, 121, 126, 20, 9, 7, 115],⟨areaIndex (4,5,7),true,(77503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[97, 113, 12, 127, 13, 30, 23],⟨areaIndex (4,7,8),true,(16099/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[97, 111, 13, 15, 6, 80, 7],⟨areaIndex (2,5,7),false,(9329/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[75, 21, 26, 124, 146, 145, 143],⟨areaIndex (0,1,7),true,(29957/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[76, 19, 121, 6, 8, 131],⟨areaIndex (1,5,8),true,(56131/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(56131/500000)⟩, ⟨areaIndex (0,1,7),true,(29957/250000)⟩, ⟨areaIndex (2,5,7),false,(9329/15625)⟩,
   ⟨areaIndex (4,7,8),true,(16099/125000)⟩, ⟨areaIndex (4,5,7),true,(77503/500000)⟩, ⟨areaIndex (3,7,8),true,(102891/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(7869/62500)⟩, ⟨areaIndex (2,3,8),true,(84643/250000)⟩, ⟨areaIndex (1,7,8),true,(151489/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(333397/1000000)⟩, ⟨areaIndex (2,5,9),false,(164983/250000)⟩, ⟨areaIndex (4,5,9),true,(85017/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 112, 6, 122, 128, 120, 119],⟨areaIndex (3,4,8),true,(30493/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 113, 7, 123, 32, 24],⟨areaIndex (3,5,8),true,(6839/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[82, 113, 119, 25, 17, 11, 135],⟨areaIndex (1,2,7),true,(29961/200000)⟩⟩, .regular ⟨.polynomial 20,[8, 115],⟨areaIndex (2,3,5),true,(702741/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 135, 130],⟨areaIndex (1,2,3),true,(67161/200000)⟩⟩, .regular ⟨.polynomial 26,[5, 13, 117],⟨areaIndex (1,5,7),true,(356751/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[128, 12, 118],⟨areaIndex (2,5,7),true,(9747/31250)⟩⟩, .regular ⟨.polynomial 0,[11, 121, 118],⟨areaIndex (4,5,9),true,(170503/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 122, 118],⟨areaIndex (4,8,9),true,(39349/125000)⟩⟩, .regular ⟨.polynomial 2,[153, 2, 87, 135, 86],⟨areaIndex (0,2,7),true,(74729/500000)⟩⟩,
   .regular ⟨.polynomial 4,[142, 136, 141, 6, 112],⟨areaIndex (3,5,7),true,(175387/1000000)⟩⟩, .regular ⟨.polynomial 6,[154, 2, 149, 135, 114],⟨areaIndex (2,4,8),true,(32931/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(32931/200000)⟩, ⟨areaIndex (3,5,7),true,(175387/1000000)⟩, ⟨areaIndex (0,2,7),true,(74729/500000)⟩,
   ⟨areaIndex (4,8,9),true,(39349/125000)⟩, ⟨areaIndex (4,5,9),true,(170503/500000)⟩, ⟨areaIndex (2,5,7),true,(9747/31250)⟩,
   ⟨areaIndex (1,5,7),true,(356751/1000000)⟩, ⟨areaIndex (1,2,3),true,(67161/200000)⟩, ⟨areaIndex (2,3,5),true,(702741/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(29961/200000)⟩, ⟨areaIndex (3,5,8),true,(6839/50000)⟩, ⟨areaIndex (3,4,8),true,(30493/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[21, 10, 144, 134, 89],⟨areaIndex (1,5,8),true,(5621/50000)⟩⟩, .regular ⟨.polynomial 24,[141, 7, 133, 10, 25, 144, 90],⟨areaIndex (1,4,7),true,(40247/250000)⟩⟩,
   .regular ⟨.polynomial 32,[160, 12, 152, 146, 79, 134, 120],⟨areaIndex (1,4,8),true,(23769/250000)⟩⟩, .regular ⟨.polynomial 9,[10, 126, 147, 136, 24, 132, 92],⟨areaIndex (1,7,9),true,(3269/25000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 3, 131],⟨areaIndex (1,4,5),true,(18781/62500)⟩⟩, .regular ⟨.polynomial 31,[4, 25, 129],⟨areaIndex (1,5,7),true,(356909/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 140, 133],⟨areaIndex (2,4,5),true,(70131/200000)⟩⟩, .regular ⟨.polynomial 13,[11],⟨areaIndex (2,5,9),false,(329497/500000)⟩⟩,
   .regular ⟨.polynomial 16,[15],⟨areaIndex (1,2,5),true,(67161/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[125, 136, 158, 159, 22, 7, 3],⟨areaIndex (1,7,8),true,(76617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[126, 137, 159, 160, 12, 147, 15],⟨areaIndex (2,7,8),true,(126061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[125, 149, 154, 20, 6, 4, 143],⟨areaIndex (4,5,7),true,(38833/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(38833/250000)⟩, ⟨areaIndex (2,7,8),true,(126061/1000000)⟩, ⟨areaIndex (1,7,8),true,(76617/500000)⟩,
   ⟨areaIndex (1,2,5),true,(67161/200000)⟩, ⟨areaIndex (2,5,9),false,(329497/500000)⟩, ⟨areaIndex (2,4,5),true,(70131/200000)⟩,
   ⟨areaIndex (1,5,7),true,(356909/1000000)⟩, ⟨areaIndex (1,4,5),true,(18781/62500)⟩, ⟨areaIndex (1,7,9),true,(3269/25000)⟩,
   ⟨areaIndex (1,4,8),true,(23769/250000)⟩, ⟨areaIndex (1,4,7),true,(40247/250000)⟩, ⟨areaIndex (1,5,8),true,(5621/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[125, 141, 8, 155, 9, 23, 15],⟨areaIndex (4,7,8),true,(129099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[125, 139, 9, 11, 4, 108, 5],⟨areaIndex (2,5,7),false,(596411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[103, 15, 19, 152, 174, 173, 171],⟨areaIndex (0,1,7),true,(119909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[104, 25, 149, 34, 6, 159],⟨areaIndex (1,5,8),true,(112783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 140, 5, 150, 156, 148, 147],⟨areaIndex (3,4,8),true,(122003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 141, 6, 151, 25, 18],⟨areaIndex (3,5,8),true,(4279/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[110, 141, 147, 19, 25, 9, 163],⟨areaIndex (1,2,7),true,(75187/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 162, 157],⟨areaIndex (1,2,3),true,(168187/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 10, 144],⟨areaIndex (1,5,7),true,(359017/1000000)⟩⟩, .regular ⟨.polynomial 22,[155, 10, 145],⟨areaIndex (2,5,7),true,(312061/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 148, 145],⟨areaIndex (4,5,9),true,(85333/250000)⟩⟩, .regular ⟨.polynomial 23,[10, 149, 145],⟨areaIndex (4,8,9),true,(315099/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(315099/1000000)⟩, ⟨areaIndex (4,5,9),true,(85333/250000)⟩, ⟨areaIndex (2,5,7),true,(312061/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(359017/1000000)⟩, ⟨areaIndex (1,2,3),true,(168187/500000)⟩, ⟨areaIndex (1,2,7),true,(75187/500000)⟩,
   ⟨areaIndex (3,5,8),true,(4279/31250)⟩, ⟨areaIndex (3,4,8),true,(122003/1000000)⟩, ⟨areaIndex (1,5,8),true,(112783/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(119909/1000000)⟩, ⟨areaIndex (2,5,7),false,(596411/1000000)⟩, ⟨areaIndex (4,7,8),true,(129099/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 2,[180, 2, 114, 162, 113],⟨areaIndex (0,2,7),true,(149519/1000000)⟩⟩, .regular ⟨.polynomial 6,[180, 1, 175, 161, 140],⟨areaIndex (2,4,8),true,(164787/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 8, 170, 160, 115],⟨areaIndex (1,5,8),true,(56419/500000)⟩⟩, .regular ⟨.polynomial 24,[167, 6, 159, 8, 20, 170, 116],⟨areaIndex (1,4,7),true,(161809/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[186, 10, 178, 172, 105, 160, 146],⟨areaIndex (1,4,8),true,(47549/500000)⟩⟩, .regular ⟨.polynomial 9,[9, 152, 173, 162, 20, 158, 118],⟨areaIndex (1,7,9),true,(26213/200000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 3, 157],⟨areaIndex (1,4,5),true,(37617/125000)⟩⟩, .regular ⟨.polynomial 31,[4, 21, 155],⟨areaIndex (1,5,7),true,(11221/31250)⟩⟩,
   .regular ⟨.polynomial 10,[6, 166, 159],⟨areaIndex (2,4,5),true,(350787/1000000)⟩⟩, .regular ⟨.polynomial 13,[10],⟨areaIndex (2,5,9),false,(164667/250000)⟩⟩,
   .regular ⟨.polynomial 16,[14],⟨areaIndex (1,2,5),true,(168187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[151, 162, 184, 185, 20, 7, 3],⟨areaIndex (1,7,8),true,(76827/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(76827/500000)⟩, ⟨areaIndex (1,2,5),true,(168187/500000)⟩, ⟨areaIndex (2,5,9),false,(164667/250000)⟩,
   ⟨areaIndex (2,4,5),true,(350787/1000000)⟩, ⟨areaIndex (1,5,7),true,(11221/31250)⟩, ⟨areaIndex (1,4,5),true,(37617/125000)⟩,
   ⟨areaIndex (1,7,9),true,(26213/200000)⟩, ⟨areaIndex (1,4,8),true,(47549/500000)⟩, ⟨areaIndex (1,4,7),true,(161809/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(56419/500000)⟩, ⟨areaIndex (2,4,8),true,(164787/1000000)⟩, ⟨areaIndex (0,2,7),true,(149519/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[152, 163, 185, 186, 11, 173, 14],⟨areaIndex (2,7,8),true,(126087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[151, 175, 180, 18, 6, 4, 169],⟨areaIndex (4,5,7),true,(155409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[151, 167, 8, 181, 9, 21, 14],⟨areaIndex (4,7,8),true,(32293/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[151, 165, 9, 11, 4, 134, 5],⟨areaIndex (2,5,7),false,(596231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[129, 41, 18, 178, 200, 199, 197],⟨areaIndex (0,1,7),true,(119923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[130, 23, 175, 60, 6, 185],⟨areaIndex (1,5,8),true,(28231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 166, 5, 176, 182, 174, 173],⟨areaIndex (3,4,8),true,(30503/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 167, 6, 177, 51, 44],⟨areaIndex (3,5,8),true,(13697/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[136, 167, 173, 45, 24, 9, 189],⟨areaIndex (1,2,7),true,(150509/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 188, 183],⟨areaIndex (1,2,3),true,(336509/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 10, 170],⟨areaIndex (1,5,7),true,(179789/500000)⟩⟩, .regular ⟨.polynomial 22,[181, 10, 171],⟨areaIndex (2,5,7),true,(312087/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(312087/1000000)⟩, ⟨areaIndex (1,5,7),true,(179789/500000)⟩, ⟨areaIndex (1,2,3),true,(336509/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(150509/1000000)⟩, ⟨areaIndex (3,5,8),true,(13697/100000)⟩, ⟨areaIndex (3,4,8),true,(30503/250000)⟩,
   ⟨areaIndex (1,5,8),true,(28231/250000)⟩, ⟨areaIndex (0,1,7),true,(119923/1000000)⟩, ⟨areaIndex (2,5,7),false,(596231/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(32293/250000)⟩, ⟨areaIndex (4,5,7),true,(155409/1000000)⟩, ⟨areaIndex (2,7,8),true,(126087/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 0,[10, 174, 171],⟨areaIndex (4,5,9),true,(341409/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 175, 171],⟨areaIndex (4,8,9),true,(78793/250000)⟩⟩,
   .regular ⟨.polynomial 2,[206, 2, 140, 188, 139],⟨areaIndex (0,2,7),true,(149529/1000000)⟩⟩, .regular ⟨.polynomial 6,[206, 1, 201, 187, 166],⟨areaIndex (2,4,8),true,(82409/500000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 8, 196, 186, 141],⟨areaIndex (1,5,8),true,(5647/50000)⟩⟩, .regular ⟨.polynomial 24,[193, 6, 185, 8, 20, 196, 142],⟨areaIndex (1,4,7),true,(162009/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[212, 10, 204, 198, 131, 186, 172],⟨areaIndex (1,4,8),true,(1486/15625)⟩⟩, .regular ⟨.polynomial 9,[9, 178, 199, 188, 20, 184, 144],⟨areaIndex (1,7,9),true,(131137/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 20, 180],⟨areaIndex (1,5,7),true,(179797/500000)⟩⟩, .regular ⟨.polynomial 10,[5, 191, 184],⟨areaIndex (2,4,5),true,(175409/500000)⟩⟩,
   .regular ⟨.polynomial 13,[9],⟨areaIndex (2,5,9),false,(658591/1000000)⟩⟩, .regular ⟨.polynomial 16,[13],⟨areaIndex (1,2,5),true,(336509/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(336509/1000000)⟩, ⟨areaIndex (2,5,9),false,(658591/1000000)⟩, ⟨areaIndex (2,4,5),true,(175409/500000)⟩,
   ⟨areaIndex (1,5,7),true,(179797/500000)⟩, ⟨areaIndex (1,7,9),true,(131137/1000000)⟩, ⟨areaIndex (1,4,8),true,(1486/15625)⟩,
   ⟨areaIndex (1,4,7),true,(162009/1000000)⟩, ⟨areaIndex (1,5,8),true,(5647/50000)⟩, ⟨areaIndex (2,4,8),true,(82409/500000)⟩,
   ⟨areaIndex (0,2,7),true,(149529/1000000)⟩, ⟨areaIndex (4,8,9),true,(78793/250000)⟩, ⟨areaIndex (4,5,9),true,(341409/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[176, 187, 209, 210, 19, 6, 3],⟨areaIndex (1,7,8),true,(19219/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[177, 188, 210, 211, 10, 198, 13],⟨areaIndex (2,7,8),true,(126091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[175, 191, 6, 205, 7, 19, 12],⟨areaIndex (4,7,8),true,(12919/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[175, 189, 7, 9, 3, 158, 4],⟨areaIndex (2,5,7),false,(149047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[153, 65, 16, 202, 224, 223, 221],⟨areaIndex (0,1,7),true,(4797/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[154, 21, 199, 84, 5, 209],⟨areaIndex (1,5,8),true,(353/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 190, 4, 200, 206, 198, 197],⟨areaIndex (3,4,8),true,(61007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 191, 5, 201, 75, 68],⟨areaIndex (3,5,8),true,(6849/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[160, 191, 197, 69, 22, 8, 213],⟨areaIndex (1,2,7),true,(150541/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 212, 207],⟨areaIndex (1,2,3),true,(336541/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 9, 194],⟨areaIndex (1,5,7),true,(11241/31250)⟩⟩, .regular ⟨.polynomial 22,[205, 9, 195],⟨areaIndex (2,5,7),true,(312091/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(312091/1000000)⟩, ⟨areaIndex (1,5,7),true,(11241/31250)⟩, ⟨areaIndex (1,2,3),true,(336541/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(150541/1000000)⟩, ⟨areaIndex (3,5,8),true,(6849/50000)⟩, ⟨areaIndex (3,4,8),true,(61007/500000)⟩,
   ⟨areaIndex (1,5,8),true,(353/3125)⟩, ⟨areaIndex (0,1,7),true,(4797/40000)⟩, ⟨areaIndex (2,5,7),false,(149047/250000)⟩,
   ⟨areaIndex (4,7,8),true,(12919/100000)⟩, ⟨areaIndex (2,7,8),true,(126091/1000000)⟩, ⟨areaIndex (1,7,8),true,(19219/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[9, 198, 194],⟨areaIndex (4,8,9),true,(31519/100000)⟩⟩, .regular ⟨.polynomial 2,[229, 1, 163, 211, 162],⟨areaIndex (0,2,7),true,(149531/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[229, 1, 224, 210, 189],⟨areaIndex (2,4,8),true,(82413/500000)⟩⟩, .regular ⟨.polynomial 28,[15, 7, 219, 209, 164],⟨areaIndex (1,5,8),true,(28241/250000)⟩⟩,
   .regular ⟨.polynomial 24,[216, 5, 208, 7, 18, 219, 165],⟨areaIndex (1,4,7),true,(162057/1000000)⟩⟩, .regular ⟨.polynomial 33,[142, 211, 10, 167, 227, 85, 172],⟨areaIndex (0,3,8),true,(158073/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[236, 10, 228, 222, 155, 210, 196],⟨areaIndex (1,4,8),true,(19021/200000)⟩⟩, .regular ⟨.polynomial 30,[0, 3, 206],⟨areaIndex (1,4,5),true,(301069/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 19, 204],⟨areaIndex (1,5,7),true,(89929/250000)⟩⟩, .regular ⟨.polynomial 10,[6, 215, 208],⟨areaIndex (2,4,5),true,(175413/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12],⟨areaIndex (1,2,5),true,(336541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[199, 210, 232, 233, 18, 6, 2],⟨areaIndex (1,7,8),true,(76887/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(76887/500000)⟩, ⟨areaIndex (1,2,5),true,(336541/1000000)⟩, ⟨areaIndex (2,4,5),true,(175413/500000)⟩,
   ⟨areaIndex (1,5,7),true,(89929/250000)⟩, ⟨areaIndex (1,4,5),true,(301069/1000000)⟩, ⟨areaIndex (1,4,8),true,(19021/200000)⟩,
   ⟨areaIndex (0,3,8),true,(158073/1000000)⟩, ⟨areaIndex (1,4,7),true,(162057/1000000)⟩, ⟨areaIndex (1,5,8),true,(28241/250000)⟩,
   ⟨areaIndex (2,4,8),true,(82413/500000)⟩, ⟨areaIndex (0,2,7),true,(149531/1000000)⟩, ⟨areaIndex (4,8,9),true,(31519/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[200, 211, 233, 234, 10, 221, 12],⟨areaIndex (2,7,8),true,(31523/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[199, 223, 228, 16, 5, 3, 217],⟨areaIndex (4,5,7),true,(19429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[175, 18, 220, 105, 3, 230],⟨areaIndex (1,5,8),true,(112969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[179, 210, 216, 88, 17, 4, 232],⟨areaIndex (1,2,7),true,(37637/250000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 231, 226],⟨areaIndex (1,2,3),true,(84137/250000)⟩⟩, .regular ⟨.polynomial 26,[2, 5, 213],⟨areaIndex (1,5,7),true,(359743/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 216, 213],⟨areaIndex (4,5,9),true,(42679/125000)⟩⟩, .regular ⟨.polynomial 24,[231, 1, 223, 3, 9, 234, 180],⟨areaIndex (1,4,7),true,(40517/250000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 215, 236, 225, 9, 221, 181],⟨areaIndex (1,7,9),true,(65579/500000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (2,5,9),false,(82321/125000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (1,2,5),true,(84137/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[207, 221, 2, 3, 0, 190, 1],⟨areaIndex (2,5,7),false,(23847/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(23847/40000)⟩, ⟨areaIndex (1,2,5),true,(84137/250000)⟩, ⟨areaIndex (2,5,9),false,(82321/125000)⟩,
   ⟨areaIndex (1,7,9),true,(65579/500000)⟩, ⟨areaIndex (1,4,7),true,(40517/250000)⟩, ⟨areaIndex (4,5,9),true,(42679/125000)⟩,
   ⟨areaIndex (1,5,7),true,(359743/1000000)⟩, ⟨areaIndex (1,2,3),true,(84137/250000)⟩, ⟨areaIndex (1,2,7),true,(37637/250000)⟩,
   ⟨areaIndex (1,5,8),true,(112969/1000000)⟩, ⟨areaIndex (4,5,7),true,(19429/125000)⟩, ⟨areaIndex (2,7,8),true,(31523/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 220, 11, 230, 104, 97],⟨areaIndex (3,5,8),true,(136983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[189, 220, 226, 98, 8, 2, 242],⟨areaIndex (1,2,7),true,(3011/20000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 247, 1],⟨areaIndex (0,3,5),true,(48507/125000)⟩⟩, .regular ⟨.polynomial 21,[1, 242, 237],⟨areaIndex (1,2,3),true,(6731/20000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 223, 244, 233, 5, 229, 189],⟨areaIndex (1,7,9),true,(131159/1000000)⟩⟩, .regular ⟨.polynomial 35,[244, 0, 230],⟨areaIndex (1,3,9),true,(317159/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(317159/1000000)⟩, ⟨areaIndex (1,7,9),true,(131159/1000000)⟩, ⟨areaIndex (1,2,3),true,(6731/20000)⟩,
   ⟨areaIndex (0,3,5),true,(48507/125000)⟩, ⟨areaIndex (1,2,7),true,(3011/20000)⟩, ⟨areaIndex (3,5,8),true,(136983/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(48507/125000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(6731/20000)⟩,
   ⟨areaIndex (1,2,7),true,(3011/20000)⟩, ⟨areaIndex (1,3,9),true,(317159/1000000)⟩, ⟨areaIndex (1,7,9),true,(131159/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(136983/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmpmStage0
