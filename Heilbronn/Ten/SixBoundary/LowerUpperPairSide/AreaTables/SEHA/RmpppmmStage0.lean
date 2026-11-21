module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(25359/40000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((7592/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((421623/1000000),(907/1000)), ((60101/500000),(788609/1000000)), ((21133/200000),(640809/1000000)), ((10339/31250),(872811/1000000)), ((71/100),(1)), ((119863/1000000),(590863/1000000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(34986702417/40000000000)⟩, ⟨areaIndex (0,1,3),false,(31800828297/40000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(5163122863/40000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(209674503/1000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(3371288391/10000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (34986702417/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (31800828297/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (5163122863/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (209674503/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (3371288391/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 1 2 3 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 2 3 4 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 1 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 0 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 2 4 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 7 1 3 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-105741/100000),[(1,3,5)]), ((-105741/100000),[(1,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-1023/1000),[(1,3,4)]), ((-1023/1000),[(1,4,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,5,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (3,5,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,8,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 5 0 1 3 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 0 3 4 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 0 3 8 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 7 2 3 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 8 0 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 0 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,4,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation48 : Relation := .fan (0,5,7) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 3 0 2 5 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 29, 18],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[39, 29, 38, 31, 8],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 36, 47, 37, 13],⟨areaIndex (3,5,7),true,(113819/1000000)⟩⟩, .regular ⟨.polynomial 3,[49, 22, 47, 25, 3],⟨areaIndex (0,3,4),true,(63743/500000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 21, 39, 32, 7],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 17, 29, 2, 4],⟨areaIndex (3,5,8),true,(9639/100000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 61, 31, 60, 35, 59, 9],⟨areaIndex (0,1,7),true,(100553/1000000)⟩⟩, .regular ⟨.polynomial 7,[28, 54, 20, 57, 23, 56, 8],⟨areaIndex (0,2,7),true,(116809/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 48, 30, 60, 43, 50, 13],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 9,[58, 3, 51, 39, 57, 31, 18],⟨areaIndex (2,4,8),true,(120079/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 40, 33, 32, 36, 7, 10],⟨areaIndex (2,4,7),true,(20581/200000)⟩⟩, .regular ⟨.polynomial 11,[46, 24, 42, 32, 6, 26, 11],⟨areaIndex (1,4,7),true,(26183/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(26183/250000)⟩, ⟨areaIndex (2,4,7),true,(20581/200000)⟩, ⟨areaIndex (2,4,8),true,(120079/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (0,2,7),true,(116809/1000000)⟩, ⟨areaIndex (0,1,7),true,(100553/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(9639/100000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (0,3,4),true,(63743/500000)⟩,
   ⟨areaIndex (3,5,7),true,(113819/1000000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 26, 47, 54, 65, 32, 21],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 13,[63, 26, 9, 36, 62, 29, 17],⟨areaIndex (0,7,9),true,(102017/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 37, 41, 30, 44, 27, 18],⟨areaIndex (5,7,9),true,(151457/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 60, 49],⟨areaIndex (0,1,3),true,(286553/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 61, 45],⟨areaIndex (0,2,3),true,(302809/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 57, 11],⟨areaIndex (0,3,5),true,(60369/200000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 4, 34],⟨areaIndex (0,3,9),true,(288017/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 7, 40],⟨areaIndex (1,3,4),true,(72683/250000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 52, 34],⟨areaIndex (1,4,5),true,(298639/1000000)⟩⟩, .regular ⟨.polynomial 21,[50, 10, 42],⟨areaIndex (2,3,4),true,(57781/200000)⟩⟩,
   .regular ⟨.polynomial 22,[41],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 23,[45],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (2,3,4),true,(57781/200000)⟩,
   ⟨areaIndex (1,4,5),true,(298639/1000000)⟩, ⟨areaIndex (1,3,4),true,(72683/250000)⟩, ⟨areaIndex (0,3,9),true,(288017/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(60369/200000)⟩, ⟨areaIndex (0,2,3),true,(302809/1000000)⟩, ⟨areaIndex (0,1,3),true,(286553/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(151457/1000000)⟩, ⟨areaIndex (0,7,9),true,(102017/1000000)⟩, ⟨areaIndex (1,4,8),true,(112639/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [59, 0] ⟨areaIndex (1,5,9),true,(35477/200000)⟩, .support 25 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (1023/1000)⟩ [5, 26] ⟨areaIndex (1,4,9),true,(65139/500000)⟩,
   .regular ⟨.polynomial 26,[69],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 27,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(142219/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[40, 63, 74, 22, 82, 35],⟨areaIndex (1,5,7),false,(149527/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[41, 64, 75, 23, 3, 68, 2],⟨areaIndex (2,5,7),false,(325643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[42, 65, 76, 24, 13, 66],⟨areaIndex (3,5,7),true,(29123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[43, 66, 77, 25, 75, 11, 54],⟨areaIndex (4,5,7),true,(138813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[41, 47, 73, 75, 17, 13, 68],⟨areaIndex (1,3,8),true,(33589/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[42, 48, 74, 76, 27, 22, 67],⟨areaIndex (1,7,8),true,(61221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[43, 49, 75, 77, 86, 9, 10],⟨areaIndex (1,8,9),true,(53791/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(53791/500000)⟩, ⟨areaIndex (1,7,8),true,(61221/500000)⟩, ⟨areaIndex (1,3,8),true,(33589/100000)⟩,
   ⟨areaIndex (4,5,7),true,(138813/1000000)⟩, ⟨areaIndex (3,5,7),true,(29123/250000)⟩, ⟨areaIndex (2,5,7),false,(325643/500000)⟩,
   ⟨areaIndex (1,5,7),false,(149527/200000)⟩, ⟨areaIndex (2,4,5),false,(142219/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(65139/500000)⟩, ⟨areaIndex (1,5,9),true,(35477/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[44, 50, 76, 78, 19, 14, 66],⟨areaIndex (2,3,8),true,(169563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[45, 51, 77, 79, 29, 26, 62],⟨areaIndex (2,7,8),true,(62839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[46, 52, 78, 80, 83, 59, 6],⟨areaIndex (3,7,8),true,(19163/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[45, 7, 72, 73, 76, 67, 37],⟨areaIndex (2,7,9),true,(9417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[46, 34, 72, 6, 77, 68, 38],⟨areaIndex (2,8,9),true,(97227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[11, 53, 6, 73, 76, 9],⟨areaIndex (3,5,8),true,(50409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 10, 67, 71, 97, 26, 95],⟨areaIndex (0,1,7),true,(76269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[15, 1, 67, 6, 45, 19],⟨areaIndex (3,8,9),false,(16847/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[15, 58, 68, 34, 4, 57, 29],⟨areaIndex (7,8,9),true,(6439/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 57, 7, 69, 23, 67, 66],⟨areaIndex (3,4,8),true,(60487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 58, 8, 70, 76, 14],⟨areaIndex (3,5,8),true,(115733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[48, 60, 63, 68, 30, 96, 94],⟨areaIndex (0,2,7),true,(167773/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(167773/1000000)⟩, ⟨areaIndex (3,5,8),true,(115733/1000000)⟩, ⟨areaIndex (3,4,8),true,(60487/500000)⟩,
   ⟨areaIndex (7,8,9),true,(6439/62500)⟩, ⟨areaIndex (3,8,9),false,(16847/25000)⟩, ⟨areaIndex (0,1,7),true,(76269/500000)⟩,
   ⟨areaIndex (3,5,8),true,(50409/500000)⟩, ⟨areaIndex (2,8,9),true,(97227/1000000)⟩, ⟨areaIndex (2,7,9),true,(9417/100000)⟩,
   ⟨areaIndex (3,7,8),true,(19163/200000)⟩, ⟨areaIndex (2,7,8),true,(62839/500000)⟩, ⟨areaIndex (2,3,8),true,(169563/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[49, 61, 64, 69, 14, 35, 12],⟨areaIndex (1,7,8),true,(73011/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[50, 62, 65, 70, 12, 39, 8],⟨areaIndex (2,7,8),true,(140837/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 62],⟨areaIndex (1,3,5),true,(139133/200000)⟩⟩, .regular ⟨.polynomial 30,[12, 63],⟨areaIndex (2,3,5),true,(139133/200000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 97, 86],⟨areaIndex (0,1,3),true,(169269/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 98, 82],⟨areaIndex (0,2,3),true,(353773/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[45, 94, 7],⟨areaIndex (0,3,5),true,(80297/250000)⟩⟩, .regular ⟨.polynomial 34,[87, 6, 67],⟨areaIndex (1,5,7),true,(166011/500000)⟩⟩,
   .regular ⟨.polynomial 35,[80, 6, 68],⟨areaIndex (2,5,7),true,(326837/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 73, 42],⟨areaIndex (3,5,9),true,(360949/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 74, 13],⟨areaIndex (3,8,9),true,(291839/1000000)⟩⟩, .regular ⟨.polynomial 38,[114, 7, 32, 98, 69],⟨areaIndex (1,2,5),true,(6477/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(6477/62500)⟩, ⟨areaIndex (3,8,9),true,(291839/1000000)⟩, ⟨areaIndex (3,5,9),true,(360949/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(326837/1000000)⟩, ⟨areaIndex (1,5,7),true,(166011/500000)⟩, ⟨areaIndex (0,3,5),true,(80297/250000)⟩,
   ⟨areaIndex (0,2,3),true,(353773/1000000)⟩, ⟨areaIndex (0,1,3),true,(169269/500000)⟩, ⟨areaIndex (2,3,5),true,(139133/200000)⟩,
   ⟨areaIndex (1,3,5),true,(139133/200000)⟩, ⟨areaIndex (2,7,8),true,(140837/1000000)⟩, ⟨areaIndex (1,7,8),true,(73011/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[0, 88, 97, 8, 67],⟨areaIndex (2,5,9),true,(10711/100000)⟩⟩, .regular ⟨.polynomial 2,[6, 95, 106, 10, 72],⟨areaIndex (3,5,7),true,(118949/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[101, 4, 11, 90, 34],⟨areaIndex (1,3,9),true,(5417/50000)⟩⟩, .regular ⟨.polynomial 39,[106, 82, 104, 85, 40],⟨areaIndex (0,3,4),true,(161927/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 76, 88, 2, 33],⟨areaIndex (3,5,8),true,(58161/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 8, 99, 38, 110, 5, 37],⟨areaIndex (0,1,7),true,(6449/40000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 90, 20, 39, 108, 14, 37],⟨areaIndex (0,3,8),true,(159623/1000000)⟩⟩, .regular ⟨.polynomial 42,[0, 6, 8, 40, 48, 91, 39],⟨areaIndex (0,8,9),true,(69077/500000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 81, 43, 89, 5, 35, 44],⟨areaIndex (1,4,7),true,(7641/62500)⟩⟩, .regular ⟨.polynomial 43,[17, 82, 8, 90, 97, 36, 45],⟨areaIndex (2,4,7),true,(6953/62500)⟩⟩,
   .regular ⟨.polynomial 12,[17, 84, 19, 112, 123, 24, 79],⟨areaIndex (1,4,8),true,(61031/500000)⟩⟩, .regular ⟨.polynomial 44,[17, 85, 19, 113, 44, 25, 80],⟨areaIndex (2,4,8),true,(149237/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(149237/1000000)⟩, ⟨areaIndex (1,4,8),true,(61031/500000)⟩, ⟨areaIndex (2,4,7),true,(6953/62500)⟩,
   ⟨areaIndex (1,4,7),true,(7641/62500)⟩, ⟨areaIndex (0,8,9),true,(69077/500000)⟩, ⟨areaIndex (0,3,8),true,(159623/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(6449/40000)⟩, ⟨areaIndex (3,5,8),true,(58161/500000)⟩, ⟨areaIndex (0,3,4),true,(161927/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(5417/50000)⟩, ⟨areaIndex (3,5,7),true,(118949/1000000)⟩, ⟨areaIndex (2,5,9),true,(10711/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[18, 57, 17, 32, 45, 88, 44],⟨areaIndex (0,7,9),true,(12103/100000)⟩⟩, .regular ⟨.polynomial 14,[95, 33, 100, 89, 21, 86, 77],⟨areaIndex (5,7,9),true,(75923/500000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 119, 108],⟨areaIndex (0,1,3),true,(13889/40000)⟩⟩, .regular ⟨.polynomial 17,[8, 115, 10],⟨areaIndex (0,3,5),true,(73789/200000)⟩⟩,
   .regular ⟨.polynomial 18,[121, 3, 92],⟨areaIndex (0,3,9),true,(30703/100000)⟩⟩, .regular ⟨.polynomial 19,[111, 8, 98],⟨areaIndex (1,3,4),true,(9633/31250)⟩⟩,
   .regular ⟨.polynomial 20,[7, 110, 92],⟨areaIndex (1,4,5),true,(154031/500000)⟩⟩, .regular ⟨.polynomial 21,[108, 9, 100],⟨areaIndex (2,3,4),true,(9289/31250)⟩⟩,
   .regular ⟨.polynomial 46,[8, 104, 94],⟨areaIndex (2,4,5),true,(335237/1000000)⟩⟩, .support 24 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [30, 57] ⟨areaIndex (1,5,9),true,(177811/1000000)⟩,
   .support 47 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [48, 38] ⟨areaIndex (1,8,9),true,(114629/1000000)⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(21961/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(21961/31250)⟩, ⟨areaIndex (1,8,9),true,(114629/1000000)⟩, ⟨areaIndex (1,5,9),true,(177811/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(335237/1000000)⟩, ⟨areaIndex (2,3,4),true,(9289/31250)⟩, ⟨areaIndex (1,4,5),true,(154031/500000)⟩,
   ⟨areaIndex (1,3,4),true,(9633/31250)⟩, ⟨areaIndex (0,3,9),true,(30703/100000)⟩, ⟨areaIndex (0,3,5),true,(73789/200000)⟩,
   ⟨areaIndex (0,1,3),true,(13889/40000)⟩, ⟨areaIndex (5,7,9),true,(75923/500000)⟩, ⟨areaIndex (0,7,9),true,(12103/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(664763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[96, 119, 130, 19, 58, 25, 57],⟨areaIndex (2,5,7),false,(650043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[97, 120, 131, 20, 10, 35],⟨areaIndex (3,5,7),true,(15567/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[98, 121, 132, 21, 130, 8, 109],⟨areaIndex (4,5,7),true,(27983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[96, 102, 128, 130, 13, 10, 37],⟨areaIndex (1,3,8),true,(359361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[97, 103, 129, 131, 35, 9, 37],⟨areaIndex (2,3,8),true,(351777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[98, 104, 130, 132, 42, 20, 33],⟨areaIndex (2,7,8),true,(143863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[99, 105, 131, 133, 136, 112, 4],⟨areaIndex (3,7,8),true,(96779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[98, 5, 36, 126, 129, 120, 31],⟨areaIndex (2,7,9),true,(3773/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[99, 28, 125, 4, 130, 121, 32],⟨areaIndex (2,8,9),true,(2453/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[66, 7, 37, 123, 149, 19, 147],⟨areaIndex (0,1,7),true,(184609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[67, 30, 119, 5, 97, 71],⟨areaIndex (3,8,9),false,(334437/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(334437/500000)⟩, ⟨areaIndex (0,1,7),true,(184609/1000000)⟩, ⟨areaIndex (2,8,9),true,(2453/25000)⟩,
   ⟨areaIndex (2,7,9),true,(3773/40000)⟩, ⟨areaIndex (3,7,8),true,(96779/1000000)⟩, ⟨areaIndex (2,7,8),true,(143863/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(351777/1000000)⟩, ⟨areaIndex (1,3,8),true,(359361/1000000)⟩, ⟨areaIndex (4,5,7),true,(27983/200000)⟩,
   ⟨areaIndex (3,5,7),true,(15567/125000)⟩, ⟨areaIndex (2,5,7),false,(650043/1000000)⟩, ⟨areaIndex (2,3,4),false,(664763/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 110, 120, 24, 3, 109, 22],⟨areaIndex (7,8,9),true,(105671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 109, 6, 121, 17, 119, 118],⟨areaIndex (3,4,8),true,(122221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 110, 7, 122, 46, 11],⟨areaIndex (3,5,8),true,(3667/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[100, 112, 115, 120, 45, 148, 146],⟨areaIndex (0,2,7),true,(22021/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[101, 113, 116, 121, 33, 142, 32],⟨areaIndex (0,7,8),true,(27853/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[102, 114, 117, 122, 12, 30, 18],⟨areaIndex (1,7,8),true,(78083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[103, 115, 118, 123, 12, 30, 8],⟨areaIndex (2,7,8),true,(74161/500000)⟩⟩, .regular ⟨.polynomial 29,[11, 115],⟨areaIndex (1,3,5),true,(696629/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 116],⟨areaIndex (2,3,5),true,(696629/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 150, 139],⟨areaIndex (0,1,3),true,(370609/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 151, 135],⟨areaIndex (0,2,3),true,(45271/125000)⟩⟩, .regular ⟨.polynomial 33,[40, 147, 8],⟨areaIndex (0,3,5),true,(369967/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(369967/1000000)⟩, ⟨areaIndex (0,2,3),true,(45271/125000)⟩, ⟨areaIndex (0,1,3),true,(370609/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(696629/1000000)⟩, ⟨areaIndex (1,3,5),true,(696629/1000000)⟩, ⟨areaIndex (2,7,8),true,(74161/500000)⟩,
   ⟨areaIndex (1,7,8),true,(78083/500000)⟩, ⟨areaIndex (0,7,8),true,(27853/250000)⟩, ⟨areaIndex (0,2,7),true,(22021/125000)⟩,
   ⟨areaIndex (3,5,8),true,(3667/31250)⟩, ⟨areaIndex (3,4,8),true,(122221/1000000)⟩, ⟨areaIndex (7,8,9),true,(105671/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 48,[148, 7, 120],⟨areaIndex (0,5,7),true,(74353/250000)⟩⟩, .regular ⟨.polynomial 34,[141, 7, 121],⟨areaIndex (1,5,7),true,(171083/500000)⟩⟩,
   .regular ⟨.polynomial 35,[134, 7, 122],⟨areaIndex (2,5,7),true,(167161/500000)⟩⟩, .regular ⟨.polynomial 36,[24, 127, 37],⟨areaIndex (3,5,9),true,(184691/500000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 128, 15],⟨areaIndex (3,8,9),true,(5909/20000)⟩⟩, .regular ⟨.polynomial 38,[168, 8, 86, 152, 123],⟨areaIndex (1,2,5),true,(51867/500000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 142, 151, 9, 121],⟨areaIndex (2,5,9),true,(107253/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 149, 160, 11, 126],⟨areaIndex (3,5,7),true,(3899/31250)⟩⟩,
   .regular ⟨.polynomial 3,[8, 135, 39, 138, 92],⟨areaIndex (0,3,4),true,(167409/1000000)⟩⟩, .regular ⟨.polynomial 4,[156, 5, 13, 145, 89],⟨areaIndex (1,3,9),true,(13663/125000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 130, 142, 2, 32],⟨areaIndex (3,5,8),true,(23503/200000)⟩⟩, .regular ⟨.polynomial 49,[92, 153, 8, 13, 10, 158, 125],⟨areaIndex (0,2,7),true,(179271/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(179271/1000000)⟩, ⟨areaIndex (3,5,8),true,(23503/200000)⟩, ⟨areaIndex (1,3,9),true,(13663/125000)⟩,
   ⟨areaIndex (0,3,4),true,(167409/1000000)⟩, ⟨areaIndex (3,5,7),true,(3899/31250)⟩, ⟨areaIndex (2,5,9),true,(107253/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(51867/500000)⟩, ⟨areaIndex (3,8,9),true,(5909/20000)⟩, ⟨areaIndex (3,5,9),true,(184691/500000)⟩,
   ⟨areaIndex (2,5,7),true,(167161/500000)⟩, ⟨areaIndex (1,5,7),true,(171083/500000)⟩, ⟨areaIndex (0,5,7),true,(74353/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[3, 144, 22, 93, 162, 15, 36],⟨areaIndex (0,3,8),true,(162867/1000000)⟩⟩, .regular ⟨.polynomial 42,[0, 6, 8, 94, 44, 145, 93],⟨areaIndex (0,8,9),true,(141623/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 135, 40, 143, 4, 34, 98],⟨areaIndex (1,4,7),true,(122743/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 136, 8, 144, 151, 35, 99],⟨areaIndex (2,4,7),true,(111509/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 138, 20, 166, 177, 26, 133],⟨areaIndex (1,4,8),true,(31421/250000)⟩⟩, .regular ⟨.polynomial 44,[18, 139, 20, 167, 98, 27, 134],⟨areaIndex (2,4,8),true,(150621/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 52, 18, 33, 99, 142, 98],⟨areaIndex (0,7,9),true,(25543/200000)⟩⟩, .regular ⟨.polynomial 14,[149, 34, 46, 143, 22, 140, 42],⟨areaIndex (5,7,9),true,(157553/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 173, 157],⟨areaIndex (0,2,3),true,(365271/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 169, 10],⟨areaIndex (0,3,5),true,(186691/500000)⟩⟩,
   .regular ⟨.polynomial 18,[175, 3, 146],⟨areaIndex (0,3,9),true,(62743/200000)⟩⟩, .regular ⟨.polynomial 19,[165, 8, 152],⟨areaIndex (1,3,4),true,(308743/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(308743/1000000)⟩, ⟨areaIndex (0,3,9),true,(62743/200000)⟩, ⟨areaIndex (0,3,5),true,(186691/500000)⟩,
   ⟨areaIndex (0,2,3),true,(365271/1000000)⟩, ⟨areaIndex (5,7,9),true,(157553/1000000)⟩, ⟨areaIndex (0,7,9),true,(25543/200000)⟩,
   ⟨areaIndex (2,4,8),true,(150621/1000000)⟩, ⟨areaIndex (1,4,8),true,(31421/250000)⟩, ⟨areaIndex (2,4,7),true,(111509/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(122743/1000000)⟩, ⟨areaIndex (0,8,9),true,(141623/1000000)⟩, ⟨areaIndex (0,3,8),true,(162867/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[7, 164, 146],⟨areaIndex (1,4,5),true,(77921/250000)⟩⟩, .regular ⟨.polynomial 21,[162, 9, 154],⟨areaIndex (2,3,4),true,(297509/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 158, 148],⟨areaIndex (2,4,5),true,(336621/1000000)⟩⟩, .support 24 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [31, 111] ⟨areaIndex (1,5,9),true,(178057/1000000)⟩,
   .support 47 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [47, 40] ⟨areaIndex (1,8,9),true,(124397/1000000)⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(702491/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(663379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[150, 173, 184, 44, 112, 25, 111],⟨areaIndex (2,5,7),false,(650031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[151, 174, 185, 45, 10, 36],⟨areaIndex (3,5,7),true,(125167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[152, 175, 186, 46, 184, 8, 163],⟨areaIndex (4,5,7),true,(140339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[150, 156, 182, 184, 36, 10, 38],⟨areaIndex (1,3,8),true,(7253/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[151, 157, 183, 185, 14, 9, 38],⟨areaIndex (2,3,8),true,(353469/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(353469/1000000)⟩, ⟨areaIndex (1,3,8),true,(7253/20000)⟩, ⟨areaIndex (4,5,7),true,(140339/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(125167/1000000)⟩, ⟨areaIndex (2,5,7),false,(650031/1000000)⟩, ⟨areaIndex (2,3,4),false,(663379/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(702491/1000000)⟩, ⟨areaIndex (1,8,9),true,(124397/1000000)⟩, ⟨areaIndex (1,5,9),true,(178057/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(336621/1000000)⟩, ⟨areaIndex (2,3,4),true,(297509/1000000)⟩, ⟨areaIndex (1,4,5),true,(77921/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[152, 158, 184, 186, 189, 165, 3],⟨areaIndex (3,7,8),true,(19371/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[151, 4, 35, 179, 182, 173, 30],⟨areaIndex (2,7,9),true,(47169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[152, 27, 178, 3, 183, 174, 31],⟨areaIndex (2,8,9),true,(4911/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[119, 6, 36, 176, 202, 41, 200],⟨areaIndex (0,1,7),true,(195327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 162, 172, 22, 2, 161, 20],⟨areaIndex (7,8,9),true,(107017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 161, 46, 173, 15, 171, 170],⟨areaIndex (3,4,8),true,(122259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 162, 47, 174, 45, 9],⟨areaIndex (3,5,8),true,(58787/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[152, 164, 167, 172, 30, 193, 29],⟨areaIndex (0,7,8),true,(112517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[153, 165, 168, 173, 9, 27, 15],⟨areaIndex (1,7,8),true,(81927/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[154, 166, 169, 174, 9, 27, 6],⟨areaIndex (2,7,8),true,(4653/31250)⟩⟩,
   .regular ⟨.polynomial 29,[9, 166],⟨areaIndex (1,3,5),true,(139341/200000)⟩⟩, .regular ⟨.polynomial 30,[10, 167],⟨areaIndex (2,3,5),true,(139341/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(139341/200000)⟩, ⟨areaIndex (1,3,5),true,(139341/200000)⟩, ⟨areaIndex (2,7,8),true,(4653/31250)⟩,
   ⟨areaIndex (1,7,8),true,(81927/500000)⟩, ⟨areaIndex (0,7,8),true,(112517/1000000)⟩, ⟨areaIndex (3,5,8),true,(58787/500000)⟩,
   ⟨areaIndex (3,4,8),true,(122259/1000000)⟩, ⟨areaIndex (7,8,9),true,(107017/1000000)⟩, ⟨areaIndex (0,1,7),true,(195327/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(4911/50000)⟩, ⟨areaIndex (2,7,9),true,(47169/500000)⟩, ⟨areaIndex (3,7,8),true,(19371/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[8, 201, 190],⟨areaIndex (0,1,3),true,(381327/1000000)⟩⟩, .regular ⟨.polynomial 33,[36, 197, 6],⟨areaIndex (0,3,5),true,(373441/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[198, 6, 170],⟨areaIndex (0,5,7),true,(298517/1000000)⟩⟩, .regular ⟨.polynomial 34,[191, 6, 171],⟨areaIndex (1,5,7),true,(174927/500000)⟩⟩,
   .regular ⟨.polynomial 35,[184, 6, 172],⟨areaIndex (2,5,7),true,(20931/62500)⟩⟩, .regular ⟨.polynomial 36,[20, 177, 33],⟨areaIndex (3,5,9),true,(9393/25000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 178, 13],⟨areaIndex (3,8,9),true,(37109/125000)⟩⟩, .regular ⟨.polynomial 38,[218, 7, 136, 202, 173],⟨areaIndex (1,2,5),true,(51871/500000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 192, 201, 8, 171],⟨areaIndex (2,5,9),true,(1676/15625)⟩⟩, .regular ⟨.polynomial 2,[7, 199, 210, 10, 176],⟨areaIndex (3,5,7),true,(125183/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 185, 35, 188, 142],⟨areaIndex (0,3,4),true,(169431/1000000)⟩⟩, .regular ⟨.polynomial 4,[206, 5, 12, 195, 139],⟨areaIndex (1,3,9),true,(109961/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(109961/1000000)⟩, ⟨areaIndex (0,3,4),true,(169431/1000000)⟩, ⟨areaIndex (3,5,7),true,(125183/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(1676/15625)⟩, ⟨areaIndex (1,2,5),true,(51871/500000)⟩, ⟨areaIndex (3,8,9),true,(37109/125000)⟩,
   ⟨areaIndex (3,5,9),true,(9393/25000)⟩, ⟨areaIndex (2,5,7),true,(20931/62500)⟩, ⟨areaIndex (1,5,7),true,(174927/500000)⟩,
   ⟨areaIndex (0,5,7),true,(298517/1000000)⟩, ⟨areaIndex (0,3,5),true,(373441/1000000)⟩, ⟨areaIndex (0,1,3),true,(381327/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 5,[12, 180, 192, 2, 28],⟨areaIndex (3,5,8),true,(117587/1000000)⟩⟩, .regular ⟨.polynomial 49,[142, 203, 8, 12, 10, 208, 175],⟨areaIndex (0,2,7),true,(91607/500000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 194, 20, 143, 212, 14, 32],⟨areaIndex (0,3,8),true,(8161/50000)⟩⟩, .regular ⟨.polynomial 42,[0, 6, 8, 144, 40, 195, 143],⟨areaIndex (0,8,9),true,(142789/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 185, 36, 193, 4, 30, 148],⟨areaIndex (1,4,7),true,(122957/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 186, 8, 194, 201, 31, 149],⟨areaIndex (2,4,7),true,(111569/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 188, 19, 216, 227, 24, 183],⟨areaIndex (1,4,8),true,(126829/1000000)⟩⟩, .regular ⟨.polynomial 44,[46, 189, 19, 217, 148, 25, 184],⟨areaIndex (2,4,8),true,(150969/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[47, 48, 18, 30, 149, 192, 148],⟨areaIndex (0,7,9),true,(130899/1000000)⟩⟩, .regular ⟨.polynomial 14,[199, 31, 42, 193, 21, 190, 38],⟨areaIndex (5,7,9),true,(19761/125000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 223, 207],⟨areaIndex (0,2,3),true,(184607/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 219, 10],⟨areaIndex (0,3,5),true,(373807/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(373807/1000000)⟩, ⟨areaIndex (0,2,3),true,(184607/500000)⟩, ⟨areaIndex (5,7,9),true,(19761/125000)⟩,
   ⟨areaIndex (0,7,9),true,(130899/1000000)⟩, ⟨areaIndex (2,4,8),true,(150969/1000000)⟩, ⟨areaIndex (1,4,8),true,(126829/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(111569/1000000)⟩, ⟨areaIndex (1,4,7),true,(122957/1000000)⟩, ⟨areaIndex (0,8,9),true,(142789/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(8161/50000)⟩, ⟨areaIndex (0,2,7),true,(91607/500000)⟩, ⟨areaIndex (3,5,8),true,(117587/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[225, 3, 196],⟨areaIndex (0,3,9),true,(316899/1000000)⟩⟩, .regular ⟨.polynomial 19,[215, 8, 202],⟨areaIndex (1,3,4),true,(308957/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 214, 196],⟨areaIndex (1,4,5),true,(312829/1000000)⟩⟩, .regular ⟨.polynomial 21,[212, 9, 204],⟨areaIndex (2,3,4),true,(297569/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 208, 198],⟨areaIndex (2,4,5),true,(336969/1000000)⟩⟩, .support 24 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [30, 161] ⟨areaIndex (1,5,9),true,(178077/1000000)⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,5),false,(702431/1000000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(663031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[199, 222, 233, 40, 161, 24, 160],⟨areaIndex (2,5,7),false,(65003/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[200, 223, 234, 41, 9, 34],⟨areaIndex (3,5,7),true,(62613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[201, 224, 235, 42, 233, 7, 212],⟨areaIndex (4,5,7),true,(140473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[199, 205, 231, 233, 34, 9, 36],⟨areaIndex (1,3,8),true,(182053/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(182053/500000)⟩, ⟨areaIndex (4,5,7),true,(140473/1000000)⟩, ⟨areaIndex (3,5,7),true,(62613/500000)⟩,
   ⟨areaIndex (2,5,7),false,(65003/100000)⟩, ⟨areaIndex (2,3,4),false,(663031/1000000)⟩, ⟨areaIndex (2,4,5),false,(702431/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(178077/1000000)⟩, ⟨areaIndex (2,4,5),true,(336969/1000000)⟩, ⟨areaIndex (2,3,4),true,(297569/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(312829/1000000)⟩, ⟨areaIndex (1,3,4),true,(308957/1000000)⟩, ⟨areaIndex (0,3,9),true,(316899/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[200, 206, 232, 234, 13, 8, 36],⟨areaIndex (2,3,8),true,(88499/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[201, 207, 233, 235, 238, 214, 3],⟨areaIndex (3,7,8),true,(48431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[200, 4, 34, 228, 231, 222, 29],⟨areaIndex (2,7,9),true,(94339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[201, 26, 227, 3, 232, 223, 30],⟨areaIndex (2,8,9),true,(19649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[168, 6, 35, 225, 251, 39, 249],⟨areaIndex (0,1,7),true,(9973/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 211, 221, 21, 2, 210, 19],⟨areaIndex (7,8,9),true,(53583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 210, 44, 222, 14, 220, 219],⟨areaIndex (3,4,8),true,(122267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 211, 45, 223, 43, 9],⟨areaIndex (3,5,8),true,(117593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[201, 213, 216, 221, 29, 242, 28],⟨areaIndex (0,7,8),true,(1762/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[202, 214, 217, 222, 8, 25, 5],⟨areaIndex (2,7,8),true,(149057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[178, 24, 218, 12, 241, 38, 239],⟨areaIndex (1,2,7),true,(94269/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 215],⟨areaIndex (1,3,5),true,(87089/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(87089/125000)⟩, ⟨areaIndex (1,2,7),true,(94269/1000000)⟩, ⟨areaIndex (2,7,8),true,(149057/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1762/15625)⟩, ⟨areaIndex (3,5,8),true,(117593/1000000)⟩, ⟨areaIndex (3,4,8),true,(122267/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(53583/500000)⟩, ⟨areaIndex (0,1,7),true,(9973/50000)⟩, ⟨areaIndex (2,8,9),true,(19649/200000)⟩,
   ⟨areaIndex (2,7,9),true,(94339/1000000)⟩, ⟨areaIndex (3,7,8),true,(48431/500000)⟩, ⟨areaIndex (2,3,8),true,(88499/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[10, 216],⟨areaIndex (2,3,5),true,(87089/125000)⟩⟩, .regular ⟨.polynomial 31,[8, 250, 239],⟨areaIndex (0,1,3),true,(19273/50000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 246, 6],⟨areaIndex (0,3,5),true,(373813/1000000)⟩⟩, .regular ⟨.polynomial 48,[247, 6, 219],⟨areaIndex (0,5,7),true,(18673/62500)⟩⟩,
   .regular ⟨.polynomial 35,[232, 6, 220],⟨areaIndex (2,5,7),true,(335057/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 225, 31],⟨areaIndex (3,5,9),true,(188157/500000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 226, 12],⟨areaIndex (3,8,9),true,(74257/250000)⟩⟩, .regular ⟨.polynomial 38,[266, 6, 184, 250, 221],⟨areaIndex (1,2,5),true,(103743/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 240, 249, 7, 219],⟨areaIndex (2,5,9),true,(21453/200000)⟩⟩, .regular ⟨.polynomial 2,[6, 247, 258, 9, 224],⟨areaIndex (3,5,7),true,(125227/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 233, 33, 236, 190],⟨areaIndex (0,3,4),true,(169939/1000000)⟩⟩, .regular ⟨.polynomial 4,[254, 5, 11, 243, 187],⟨areaIndex (1,3,9),true,(110023/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(110023/1000000)⟩, ⟨areaIndex (0,3,4),true,(169939/1000000)⟩, ⟨areaIndex (3,5,7),true,(125227/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(21453/200000)⟩, ⟨areaIndex (1,2,5),true,(103743/1000000)⟩, ⟨areaIndex (3,8,9),true,(74257/250000)⟩,
   ⟨areaIndex (3,5,9),true,(188157/500000)⟩, ⟨areaIndex (2,5,7),true,(335057/1000000)⟩, ⟨areaIndex (0,5,7),true,(18673/62500)⟩,
   ⟨areaIndex (0,3,5),true,(373813/1000000)⟩, ⟨areaIndex (0,1,3),true,(19273/50000)⟩, ⟨areaIndex (2,3,5),true,(87089/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 5,[11, 228, 240, 2, 27],⟨areaIndex (3,5,8),true,(23519/200000)⟩⟩, .regular ⟨.polynomial 49,[190, 251, 8, 11, 9, 256, 223],⟨areaIndex (0,2,7),true,(184699/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 242, 19, 191, 260, 13, 31],⟨areaIndex (0,3,8),true,(32661/200000)⟩⟩, .regular ⟨.polynomial 42,[0, 6, 8, 192, 38, 243, 191],⟨areaIndex (0,8,9),true,(71587/500000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 233, 34, 241, 4, 29, 196],⟨areaIndex (1,4,7),true,(12299/100000)⟩⟩, .regular ⟨.polynomial 43,[16, 234, 8, 242, 249, 30, 197],⟨areaIndex (2,4,7),true,(55793/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 236, 18, 264, 275, 23, 231],⟨areaIndex (1,4,8),true,(127267/1000000)⟩⟩, .regular ⟨.polynomial 44,[44, 237, 18, 265, 196, 24, 232],⟨areaIndex (2,4,8),true,(151389/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[45, 46, 17, 29, 197, 240, 196],⟨areaIndex (0,7,9),true,(131841/1000000)⟩⟩, .regular ⟨.polynomial 14,[247, 30, 40, 241, 20, 238, 37],⟨areaIndex (5,7,9),true,(158221/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 271, 255],⟨areaIndex (0,2,3),true,(370699/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 267, 10],⟨areaIndex (0,3,5),true,(3739/10000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(3739/10000)⟩, ⟨areaIndex (0,2,3),true,(370699/1000000)⟩, ⟨areaIndex (5,7,9),true,(158221/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(131841/1000000)⟩, ⟨areaIndex (2,4,8),true,(151389/1000000)⟩, ⟨areaIndex (1,4,8),true,(127267/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(55793/500000)⟩, ⟨areaIndex (1,4,7),true,(12299/100000)⟩, ⟨areaIndex (0,8,9),true,(71587/500000)⟩,
   ⟨areaIndex (0,3,8),true,(32661/200000)⟩, ⟨areaIndex (0,2,7),true,(184699/1000000)⟩, ⟨areaIndex (3,5,8),true,(23519/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 18,[273, 3, 244],⟨areaIndex (0,3,9),true,(317841/1000000)⟩⟩, .regular ⟨.polynomial 19,[263, 8, 250],⟨areaIndex (1,3,4),true,(30899/100000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 262, 244],⟨areaIndex (1,4,5),true,(313267/1000000)⟩⟩, .regular ⟨.polynomial 21,[260, 9, 252],⟨areaIndex (2,3,4),true,(148793/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 256, 246],⟨areaIndex (2,4,5),true,(337389/1000000)⟩⟩, .support 24 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [29, 209] ⟨areaIndex (1,5,9),true,(89039/500000)⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,5),false,(351207/500000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(662611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[247, 270, 281, 39, 8, 32],⟨areaIndex (3,5,7),true,(62619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[248, 271, 282, 40, 280, 6, 259],⟨areaIndex (4,5,7),true,(35131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[246, 252, 278, 280, 32, 8, 34],⟨areaIndex (1,3,8),true,(364627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[247, 253, 279, 281, 12, 7, 34],⟨areaIndex (2,3,8),true,(88547/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(88547/250000)⟩, ⟨areaIndex (1,3,8),true,(364627/1000000)⟩, ⟨areaIndex (4,5,7),true,(35131/250000)⟩,
   ⟨areaIndex (3,5,7),true,(62619/500000)⟩, ⟨areaIndex (2,3,4),false,(662611/1000000)⟩, ⟨areaIndex (2,4,5),false,(351207/500000)⟩,
   ⟨areaIndex (1,5,9),true,(89039/500000)⟩, ⟨areaIndex (2,4,5),true,(337389/1000000)⟩, ⟨areaIndex (2,3,4),true,(148793/500000)⟩,
   ⟨areaIndex (1,4,5),true,(313267/1000000)⟩, ⟨areaIndex (1,3,4),true,(30899/100000)⟩, ⟨areaIndex (0,3,9),true,(317841/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[248, 254, 280, 282, 285, 261, 3],⟨areaIndex (3,7,8),true,(3027/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[247, 24, 273, 2, 278, 269, 28],⟨areaIndex (2,8,9),true,(98253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[214, 5, 33, 271, 297, 36, 295],⟨areaIndex (0,1,7),true,(100519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 257, 267, 19, 48, 256, 17],⟨areaIndex (7,8,9),true,(53617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[55, 256, 42, 268, 12, 266, 265],⟨areaIndex (3,4,8),true,(12227/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[56, 257, 43, 269, 40, 8],⟨areaIndex (3,5,8),true,(29399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[247, 259, 262, 267, 27, 288, 26],⟨areaIndex (0,7,8),true,(22569/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[248, 260, 263, 268, 7, 23, 5],⟨areaIndex (2,7,8),true,(149163/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 260],⟨areaIndex (1,3,5),true,(348357/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 261],⟨areaIndex (2,3,5),true,(348357/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 295, 284],⟨areaIndex (0,1,3),true,(193519/500000)⟩⟩, .regular ⟨.polynomial 33,[32, 291, 5],⟨areaIndex (0,3,5),true,(373901/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(373901/1000000)⟩, ⟨areaIndex (0,1,3),true,(193519/500000)⟩, ⟨areaIndex (2,3,5),true,(348357/500000)⟩,
   ⟨areaIndex (1,3,5),true,(348357/500000)⟩, ⟨areaIndex (2,7,8),true,(149163/1000000)⟩, ⟨areaIndex (0,7,8),true,(22569/200000)⟩,
   ⟨areaIndex (3,5,8),true,(29399/250000)⟩, ⟨areaIndex (3,4,8),true,(12227/100000)⟩, ⟨areaIndex (7,8,9),true,(53617/500000)⟩,
   ⟨areaIndex (0,1,7),true,(100519/500000)⟩, ⟨areaIndex (2,8,9),true,(98253/1000000)⟩, ⟨areaIndex (3,7,8),true,(3027/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[292, 5, 264],⟨areaIndex (0,5,7),true,(59769/200000)⟩⟩, .regular ⟨.polynomial 35,[277, 5, 265],⟨areaIndex (2,5,7),true,(335163/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 270, 28],⟨areaIndex (3,5,9),true,(376459/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 271, 11],⟨areaIndex (3,8,9),true,(148549/500000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 275, 27, 278, 232],⟨areaIndex (0,3,4),true,(170081/1000000)⟩⟩, .regular ⟨.polynomial 4,[296, 2, 8, 285, 229],⟨areaIndex (1,3,9),true,(55019/500000)⟩⟩,
   .regular ⟨.polynomial 49,[231, 292, 4, 7, 5, 297, 264],⟨areaIndex (0,2,7),true,(185281/1000000)⟩⟩, .regular ⟨.polynomial 41,[2, 283, 14, 232, 301, 9, 24],⟨areaIndex (0,3,8),true,(163329/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[0, 47, 4, 233, 31, 284, 232],⟨areaIndex (0,8,9),true,(28659/200000)⟩⟩, .regular ⟨.polynomial 11,[12, 274, 27, 282, 3, 23, 237],⟨areaIndex (1,4,7),true,(123/1000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 275, 49, 283, 290, 24, 238],⟨areaIndex (2,4,7),true,(13949/125000)⟩⟩, .regular ⟨.polynomial 12,[12, 277, 14, 305, 316, 18, 272],⟨areaIndex (1,4,8),true,(63717/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(63717/500000)⟩, ⟨areaIndex (2,4,7),true,(13949/125000)⟩, ⟨areaIndex (1,4,7),true,(123/1000)⟩,
   ⟨areaIndex (0,8,9),true,(28659/200000)⟩, ⟨areaIndex (0,3,8),true,(163329/1000000)⟩, ⟨areaIndex (0,2,7),true,(185281/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(55019/500000)⟩, ⟨areaIndex (0,3,4),true,(170081/1000000)⟩, ⟨areaIndex (3,8,9),true,(148549/500000)⟩,
   ⟨areaIndex (3,5,9),true,(376459/1000000)⟩, ⟨areaIndex (2,5,7),true,(335163/1000000)⟩, ⟨areaIndex (0,5,7),true,(59769/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[37, 278, 14, 306, 237, 19, 273],⟨areaIndex (2,4,8),true,(151547/1000000)⟩⟩, .regular ⟨.polynomial 45,[38, 39, 13, 70, 238, 281, 237],⟨areaIndex (0,7,9),true,(33041/250000)⟩⟩,
   .regular ⟨.polynomial 14,[288, 71, 33, 282, 16, 279, 30],⟨areaIndex (5,7,9),true,(158381/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 312, 296],⟨areaIndex (0,2,3),true,(371281/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 308, 22],⟨areaIndex (0,3,5),true,(14957/40000)⟩⟩, .regular ⟨.polynomial 18,[314, 3, 285],⟨areaIndex (0,3,9),true,(79541/250000)⟩⟩,
   .regular ⟨.polynomial 19,[304, 8, 291],⟨areaIndex (1,3,4),true,(309/1000)⟩⟩, .regular ⟨.polynomial 20,[7, 303, 285],⟨areaIndex (1,4,5),true,(156717/500000)⟩⟩,
   .regular ⟨.polynomial 21,[301, 9, 293],⟨areaIndex (2,3,4),true,(37199/125000)⟩⟩, .regular ⟨.polynomial 46,[8, 297, 287],⟨areaIndex (2,4,5),true,(337547/1000000)⟩⟩,
   .support 24 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [25, 250] ⟨areaIndex (1,5,9),true,(178079/1000000)⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,5),false,(87801/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(87801/125000)⟩, ⟨areaIndex (1,5,9),true,(178079/1000000)⟩, ⟨areaIndex (2,4,5),true,(337547/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(37199/125000)⟩, ⟨areaIndex (1,4,5),true,(156717/500000)⟩, ⟨areaIndex (1,3,4),true,(309/1000)⟩,
   ⟨areaIndex (0,3,9),true,(79541/250000)⟩, ⟨areaIndex (0,3,5),true,(14957/40000)⟩, ⟨areaIndex (0,2,3),true,(371281/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(158381/1000000)⟩, ⟨areaIndex (0,7,9),true,(33041/250000)⟩, ⟨areaIndex (2,4,8),true,(151547/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(662453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[288, 311, 322, 34, 8, 28],⟨areaIndex (3,5,7),true,(125241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[289, 312, 323, 35, 321, 6, 300],⟨areaIndex (4,5,7),true,(140543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[287, 293, 319, 321, 28, 8, 30],⟨areaIndex (1,3,8),true,(45603/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[288, 294, 320, 322, 12, 7, 30],⟨areaIndex (2,3,8),true,(177131/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[287, 35, 313, 1, 318, 309, 68],⟨areaIndex (2,8,9),true,(19651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[254, 4, 28, 311, 337, 31, 335],⟨areaIndex (0,1,7),true,(40331/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 297, 307, 18, 88, 296, 16],⟨areaIndex (7,8,9),true,(107283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[95, 296, 36, 308, 11, 306, 305],⟨areaIndex (3,4,8),true,(122271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[96, 297, 37, 309, 35, 7],⟨areaIndex (3,5,8),true,(117597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[287, 299, 302, 307, 26, 328, 25],⟨areaIndex (0,7,8),true,(112869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[288, 300, 303, 308, 6, 22, 5],⟨areaIndex (2,7,8),true,(149203/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(149203/1000000)⟩, ⟨areaIndex (0,7,8),true,(112869/1000000)⟩, ⟨areaIndex (3,5,8),true,(117597/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(122271/1000000)⟩, ⟨areaIndex (7,8,9),true,(107283/1000000)⟩, ⟨areaIndex (0,1,7),true,(40331/200000)⟩,
   ⟨areaIndex (2,8,9),true,(19651/200000)⟩, ⟨areaIndex (2,3,8),true,(177131/500000)⟩, ⟨areaIndex (1,3,8),true,(45603/125000)⟩,
   ⟨areaIndex (4,5,7),true,(140543/1000000)⟩, ⟨areaIndex (3,5,7),true,(125241/1000000)⟩, ⟨areaIndex (2,3,4),false,(662453/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 31,[5, 333, 322],⟨areaIndex (0,1,3),true,(77531/200000)⟩⟩, .regular ⟨.polynomial 33,[29, 329, 3],⟨areaIndex (0,3,5),true,(186963/500000)⟩⟩,
   .regular ⟨.polynomial 48,[330, 3, 302],⟨areaIndex (0,5,7),true,(298869/1000000)⟩⟩, .regular ⟨.polynomial 35,[315, 3, 303],⟨areaIndex (2,5,7),true,(335203/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 308, 25],⟨areaIndex (3,5,9),true,(188311/500000)⟩⟩, .regular ⟨.polynomial 37,[52, 309, 9],⟨areaIndex (3,8,9),true,(297147/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 313, 24, 316, 270],⟨areaIndex (0,3,4),true,(10633/62500)⟩⟩, .regular ⟨.polynomial 4,[334, 2, 46, 323, 267],⟨areaIndex (1,3,9),true,(22011/200000)⟩⟩,
   .regular ⟨.polynomial 49,[269, 330, 4, 7, 5, 335, 302],⟨areaIndex (0,2,7),true,(46377/250000)⟩⟩, .regular ⟨.polynomial 41,[2, 321, 12, 270, 339, 47, 21],⟨areaIndex (0,3,8),true,(163337/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[0, 85, 4, 271, 28, 322, 270],⟨areaIndex (0,8,9),true,(8959/62500)⟩⟩, .regular ⟨.polynomial 11,[50, 312, 24, 320, 3, 20, 275],⟨areaIndex (1,4,7),true,(61503/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(61503/500000)⟩, ⟨areaIndex (0,8,9),true,(8959/62500)⟩, ⟨areaIndex (0,3,8),true,(163337/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(46377/250000)⟩, ⟨areaIndex (1,3,9),true,(22011/200000)⟩, ⟨areaIndex (0,3,4),true,(10633/62500)⟩,
   ⟨areaIndex (3,8,9),true,(297147/1000000)⟩, ⟨areaIndex (3,5,9),true,(188311/500000)⟩, ⟨areaIndex (2,5,7),true,(335203/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(298869/1000000)⟩, ⟨areaIndex (0,3,5),true,(186963/500000)⟩, ⟨areaIndex (0,1,3),true,(77531/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[50, 313, 87, 321, 328, 21, 276],⟨areaIndex (2,4,7),true,(55797/500000)⟩⟩, .regular ⟨.polynomial 12,[12, 315, 52, 343, 354, 16, 310],⟨areaIndex (1,4,8),true,(51/400)⟩⟩,
   .regular ⟨.polynomial 44,[34, 316, 52, 344, 275, 17, 311],⟨areaIndex (2,4,8),true,(151609/1000000)⟩⟩, .regular ⟨.polynomial 45,[35, 36, 13, 108, 276, 319, 275],⟨areaIndex (0,7,9),true,(132333/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[326, 109, 30, 320, 54, 317, 27],⟨areaIndex (5,7,9),true,(158441/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 350, 334],⟨areaIndex (0,2,3),true,(92877/250000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 346, 20],⟨areaIndex (0,3,5),true,(186967/500000)⟩⟩, .regular ⟨.polynomial 18,[352, 3, 323],⟨areaIndex (0,3,9),true,(318333/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[342, 8, 329],⟨areaIndex (1,3,4),true,(154503/500000)⟩⟩, .regular ⟨.polynomial 20,[7, 341, 323],⟨areaIndex (1,4,5),true,(627/2000)⟩⟩,
   .regular ⟨.polynomial 21,[339, 9, 331],⟨areaIndex (2,3,4),true,(148797/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 335, 325],⟨areaIndex (2,4,5),true,(337609/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(337609/1000000)⟩, ⟨areaIndex (2,3,4),true,(148797/500000)⟩, ⟨areaIndex (1,4,5),true,(627/2000)⟩,
   ⟨areaIndex (1,3,4),true,(154503/500000)⟩, ⟨areaIndex (0,3,9),true,(318333/1000000)⟩, ⟨areaIndex (0,3,5),true,(186967/500000)⟩,
   ⟨areaIndex (0,2,3),true,(92877/250000)⟩, ⟨areaIndex (5,7,9),true,(158441/1000000)⟩, ⟨areaIndex (0,7,9),true,(132333/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(151609/1000000)⟩, ⟨areaIndex (1,4,8),true,(51/400)⟩, ⟨areaIndex (2,4,7),true,(55797/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(351203/500000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(662391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[325, 348, 359, 31, 7, 65],⟨areaIndex (3,5,7),true,(62621/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[326, 349, 360, 32, 358, 5, 337],⟨areaIndex (4,5,7),true,(140551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[324, 330, 356, 358, 27, 7, 67],⟨areaIndex (1,3,8),true,(364903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[325, 331, 357, 359, 11, 6, 67],⟨areaIndex (2,3,8),true,(354291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[324, 32, 350, 1, 355, 346, 105],⟨areaIndex (2,8,9),true,(98257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[291, 4, 27, 348, 374, 30, 372],⟨areaIndex (0,1,7),true,(25237/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 334, 344, 17, 125, 333, 15],⟨areaIndex (7,8,9),true,(53651/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[322, 334, 337, 342, 23, 363, 22],⟨areaIndex (0,7,8),true,(56439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[323, 335, 338, 343, 4, 19, 3],⟨areaIndex (2,7,8),true,(149219/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 368, 357],⟨areaIndex (0,1,3),true,(48487/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(48487/125000)⟩, ⟨areaIndex (2,7,8),true,(149219/1000000)⟩, ⟨areaIndex (0,7,8),true,(56439/500000)⟩,
   ⟨areaIndex (7,8,9),true,(53651/500000)⟩, ⟨areaIndex (0,1,7),true,(25237/125000)⟩, ⟨areaIndex (2,8,9),true,(98257/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(354291/1000000)⟩, ⟨areaIndex (1,3,8),true,(364903/1000000)⟩, ⟨areaIndex (4,5,7),true,(140551/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(62621/500000)⟩, ⟨areaIndex (2,3,4),false,(662391/1000000)⟩, ⟨areaIndex (2,4,5),false,(351203/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 48,[364, 2, 336],⟨areaIndex (0,5,7),true,(149439/500000)⟩⟩, .regular ⟨.polynomial 35,[349, 2, 337],⟨areaIndex (2,5,7),true,(335219/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[85, 342, 5],⟨areaIndex (3,8,9),true,(148583/500000)⟩⟩, .regular ⟨.polynomial 3,[20, 346, 19, 349, 303],⟨areaIndex (0,3,4),true,(170151/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[301, 362, 2, 4, 3, 367, 334],⟨areaIndex (0,2,7),true,(185597/1000000)⟩⟩, .regular ⟨.polynomial 41,[1, 353, 44, 302, 371, 79, 16],⟨areaIndex (0,3,8),true,(163341/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[0, 117, 3, 303, 22, 354, 302],⟨areaIndex (0,8,9),true,(17921/125000)⟩⟩, .regular ⟨.polynomial 43,[81, 344, 118, 352, 359, 15, 307],⟨areaIndex (2,4,7),true,(22319/200000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 346, 83, 374, 385, 47, 341],⟨areaIndex (1,4,8),true,(5101/40000)⟩⟩, .regular ⟨.polynomial 44,[27, 347, 83, 375, 306, 48, 342],⟨areaIndex (2,4,8),true,(151633/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[28, 29, 27, 139, 307, 350, 306],⟨areaIndex (0,7,9),true,(66199/500000)⟩⟩, .regular ⟨.polynomial 14,[357, 140, 23, 351, 85, 348, 21],⟨areaIndex (5,7,9),true,(2476/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(2476/15625)⟩, ⟨areaIndex (0,7,9),true,(66199/500000)⟩, ⟨areaIndex (2,4,8),true,(151633/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(5101/40000)⟩, ⟨areaIndex (2,4,7),true,(22319/200000)⟩, ⟨areaIndex (0,8,9),true,(17921/125000)⟩,
   ⟨areaIndex (0,3,8),true,(163341/1000000)⟩, ⟨areaIndex (0,2,7),true,(185597/1000000)⟩, ⟨areaIndex (0,3,4),true,(170151/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(148583/500000)⟩, ⟨areaIndex (2,5,7),true,(335219/1000000)⟩, ⟨areaIndex (0,5,7),true,(149439/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 16,[7, 381, 365],⟨areaIndex (0,2,3),true,(371597/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 377, 51],⟨areaIndex (0,3,5),true,(186969/500000)⟩⟩,
   .regular ⟨.polynomial 18,[383, 3, 354],⟨areaIndex (0,3,9),true,(159199/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 371, 353],⟨areaIndex (1,4,5),true,(12541/40000)⟩⟩,
   .regular ⟨.polynomial 21,[369, 8, 361],⟨areaIndex (2,3,4),true,(59519/200000)⟩⟩, .regular ⟨.polynomial 46,[7, 365, 355],⟨areaIndex (2,4,5),true,(337633/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(140481/200000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(662367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[355, 378, 389, 24, 387, 4, 366],⟨areaIndex (4,5,7),true,(70277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[353, 359, 385, 387, 8, 4, 95],⟨areaIndex (2,3,8),true,(354303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[318, 31, 20, 375, 401, 22, 399],⟨areaIndex (0,1,7),true,(20199/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[348, 360, 363, 368, 17, 389, 16],⟨areaIndex (0,7,8),true,(112883/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(112883/1000000)⟩, ⟨areaIndex (0,1,7),true,(20199/100000)⟩, ⟨areaIndex (2,3,8),true,(354303/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(70277/500000)⟩, ⟨areaIndex (2,3,4),false,(662367/1000000)⟩, ⟨areaIndex (2,4,5),false,(140481/200000)⟩,
   ⟨areaIndex (2,4,5),true,(337633/1000000)⟩, ⟨areaIndex (2,3,4),true,(59519/200000)⟩, ⟨areaIndex (1,4,5),true,(12541/40000)⟩,
   ⟨areaIndex (0,3,9),true,(159199/500000)⟩, ⟨areaIndex (0,3,5),true,(186969/500000)⟩, ⟨areaIndex (0,2,3),true,(371597/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[349, 361, 364, 369, 2, 14, 29],⟨areaIndex (2,7,8),true,(5969/40000)⟩⟩, .regular ⟨.polynomial 31,[2, 394, 383],⟨areaIndex (0,1,3),true,(38799/100000)⟩⟩,
   .regular ⟨.polynomial 48,[390, 2, 362],⟨areaIndex (0,5,7),true,(298883/1000000)⟩⟩, .regular ⟨.polynomial 35,[375, 2, 363],⟨areaIndex (2,5,7),true,(13409/40000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 371, 13, 374, 328],⟨areaIndex (0,3,4),true,(2127/12500)⟩⟩, .regular ⟨.polynomial 49,[326, 387, 1, 3, 2, 392, 359],⟨areaIndex (0,2,7),true,(185631/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 378, 69, 327, 396, 104, 11],⟨areaIndex (0,3,8),true,(81671/500000)⟩⟩, .regular ⟨.polynomial 43,[105, 368, 142, 376, 383, 10, 331],⟨areaIndex (2,4,7),true,(27899/250000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 370, 106, 398, 329, 71, 365],⟨areaIndex (2,4,8),true,(75821/500000)⟩⟩, .regular ⟨.polynomial 45,[20, 21, 19, 162, 330, 373, 329],⟨areaIndex (0,7,9),true,(16553/125000)⟩⟩,
   .regular ⟨.polynomial 14,[380, 163, 16, 374, 108, 371, 14],⟨areaIndex (5,7,9),true,(158473/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 404, 388],⟨areaIndex (0,2,3),true,(371631/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(371631/1000000)⟩, ⟨areaIndex (5,7,9),true,(158473/1000000)⟩, ⟨areaIndex (0,7,9),true,(16553/125000)⟩,
   ⟨areaIndex (2,4,8),true,(75821/500000)⟩, ⟨areaIndex (2,4,7),true,(27899/250000)⟩, ⟨areaIndex (0,3,8),true,(81671/500000)⟩,
   ⟨areaIndex (0,2,7),true,(185631/1000000)⟩, ⟨areaIndex (0,3,4),true,(2127/12500)⟩, ⟨areaIndex (2,5,7),true,(13409/40000)⟩,
   ⟨areaIndex (0,5,7),true,(298883/1000000)⟩, ⟨areaIndex (0,1,3),true,(38799/100000)⟩, ⟨areaIndex (2,7,8),true,(5969/40000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 17,[5, 400, 74],⟨areaIndex (0,3,5),true,(373939/1000000)⟩⟩, .regular ⟨.polynomial 18,[406, 3, 377],⟨areaIndex (0,3,9),true,(39803/125000)⟩⟩,
   .regular ⟨.polynomial 21,[391, 6, 383],⟨areaIndex (2,3,4),true,(74399/250000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,4,5),false,(175601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[0, 378, 388, 7, 169, 377, 5],⟨areaIndex (7,8,9),true,(6707/62500)⟩⟩, .regular ⟨.polynomial 37,[124, 381, 0],⟨areaIndex (3,8,9),true,(37147/125000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 385, 4, 388, 342],⟨areaIndex (0,3,4),true,(42541/250000)⟩⟩, .regular ⟨.polynomial 41,[0, 391, 82, 340, 409, 117, 3],⟨areaIndex (0,3,8),true,(163343/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 9, 7, 173, 341, 384, 340],⟨areaIndex (0,7,9),true,(132433/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 409, 83],⟨areaIndex (0,3,5),true,(18697/50000)⟩⟩,
   .regular ⟨.polynomial 18,[415, 1, 386],⟨areaIndex (0,3,9),true,(318433/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(318433/1000000)⟩, ⟨areaIndex (0,3,5),true,(18697/50000)⟩, ⟨areaIndex (0,7,9),true,(132433/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(163343/1000000)⟩, ⟨areaIndex (0,3,4),true,(42541/250000)⟩, ⟨areaIndex (3,8,9),true,(37147/125000)⟩,
   ⟨areaIndex (7,8,9),true,(6707/62500)⟩, ⟨areaIndex (2,4,5),false,(175601/250000)⟩, ⟨areaIndex (2,3,4),true,(74399/250000)⟩,
   ⟨areaIndex (0,3,9),true,(39803/125000)⟩, ⟨areaIndex (0,3,5),true,(373939/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(18697/50000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(318433/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(132433/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(94269/1000000)⟩, ⟨areaIndex (2,4,7),true,(27899/250000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(117597/1000000)⟩, ⟨areaIndex (3,8,9),true,(37147/125000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmmStage0
