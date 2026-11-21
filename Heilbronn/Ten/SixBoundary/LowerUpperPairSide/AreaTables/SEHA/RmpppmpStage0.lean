module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmpStage0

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
   Bracket.fact (4,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(165124957113/250000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(77242167/125000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(34986702417/40000000000)⟩,
   ⟨areaIndex (0,1,3),false,(31800828297/40000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(3371288391/10000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (165124957113/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (77242167/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (3371288391/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 1 2 3 5 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 7 2 3 4 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 8 1 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 4 8 0 1 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,1,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,4,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation21 : Relation := .fan (0,1,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,5,7) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,4,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (4,8,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,3,5,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 1 3 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 0 3 4 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 0 4 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 7 1 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 0 2 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,8,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 30, 19],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[50, 37, 49, 38, 13],⟨areaIndex (3,5,7),true,(113819/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 17, 48, 28, 7],⟨areaIndex (2,4,8),true,(136349/1000000)⟩⟩, .regular ⟨.polynomial 3,[34, 17, 27, 1, 2],⟨areaIndex (3,5,8),true,(9639/100000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 61, 29, 60, 34, 59, 5],⟨areaIndex (0,1,7),true,(100553/1000000)⟩⟩, .regular ⟨.polynomial 5,[37, 50, 28, 56, 33, 53, 6],⟨areaIndex (0,4,7),true,(60063/500000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 50, 29, 60, 43, 52, 8],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 7,[59, 43, 32, 63, 52, 48, 10],⟨areaIndex (0,2,7),true,(113553/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 25, 45, 54, 63, 29, 16],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 57, 45],⟨areaIndex (0,1,3),true,(286553/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 58, 40],⟨areaIndex (0,2,3),true,(299553/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 55, 7],⟨areaIndex (0,3,5),true,(60369/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(60369/200000)⟩, ⟨areaIndex (0,2,3),true,(299553/1000000)⟩, ⟨areaIndex (0,1,3),true,(286553/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(112639/1000000)⟩, ⟨areaIndex (0,2,7),true,(113553/1000000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩,
   ⟨areaIndex (0,4,7),true,(60063/500000)⟩, ⟨areaIndex (0,1,7),true,(100553/1000000)⟩, ⟨areaIndex (3,5,8),true,(9639/100000)⟩,
   ⟨areaIndex (2,4,8),true,(136349/1000000)⟩, ⟨areaIndex (3,5,7),true,(113819/1000000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 55, 28],⟨areaIndex (0,4,9),true,(153063/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 46, 30],⟨areaIndex (1,4,5),true,(298639/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 38, 31],⟨areaIndex (2,4,5),true,(322349/1000000)⟩⟩, .regular ⟨.polynomial 15,[41],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 16,[36],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 17,[64],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[31, 55, 67, 14, 74, 22],⟨areaIndex (1,5,7),false,(149527/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[32, 56, 68, 15, 2, 60, 1],⟨areaIndex (2,5,7),false,(325643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[33, 57, 69, 16, 9, 58],⟨areaIndex (3,5,7),true,(29123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[34, 58, 70, 17, 69, 8, 45],⟨areaIndex (4,5,7),true,(138813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[30, 41, 66, 71, 69, 44, 38],⟨areaIndex (4,7,8),true,(4599/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(4599/40000)⟩, ⟨areaIndex (4,5,7),true,(138813/1000000)⟩, ⟨areaIndex (3,5,7),true,(29123/250000)⟩,
   ⟨areaIndex (2,5,7),false,(325643/500000)⟩, ⟨areaIndex (1,5,7),false,(149527/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),true,(322349/1000000)⟩, ⟨areaIndex (1,4,5),true,(298639/1000000)⟩, ⟨areaIndex (0,4,9),true,(153063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[30, 41, 68, 70, 19, 59, 58],⟨areaIndex (1,7,8),true,(116199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[31, 42, 69, 71, 14, 57, 56],⟨areaIndex (2,3,8),true,(66241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[32, 43, 70, 72, 18, 53, 51],⟨areaIndex (2,7,8),true,(117757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[33, 44, 71, 73, 75, 49, 5],⟨areaIndex (3,7,8),true,(19163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[32, 50, 63, 64, 67, 57, 54],⟨areaIndex (2,7,9),true,(2289/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[9, 43, 4, 62, 66, 7],⟨areaIndex (3,5,8),true,(50409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 8, 55, 60, 87, 20, 85],⟨areaIndex (0,1,7),true,(76269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[12, 1, 55, 5, 20, 13],⟨areaIndex (0,2,8),true,(33149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[16, 49, 56, 29, 32, 15],⟨areaIndex (4,8,9),false,(83659/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[33, 49, 4, 60, 1, 79, 75],⟨areaIndex (0,7,8),true,(3943/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[13, 48, 7, 58, 18, 61],⟨areaIndex (2,4,8),false,(501811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 49, 8, 59, 67, 58, 57],⟨areaIndex (3,4,8),true,(119559/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(119559/1000000)⟩, ⟨areaIndex (2,4,8),false,(501811/1000000)⟩, ⟨areaIndex (0,7,8),true,(3943/40000)⟩,
   ⟨areaIndex (4,8,9),false,(83659/125000)⟩, ⟨areaIndex (0,2,8),true,(33149/250000)⟩, ⟨areaIndex (0,1,7),true,(76269/500000)⟩,
   ⟨areaIndex (3,5,8),true,(50409/500000)⟩, ⟨areaIndex (2,7,9),true,(2289/20000)⟩, ⟨areaIndex (3,7,8),true,(19163/200000)⟩,
   ⟨areaIndex (2,7,8),true,(117757/1000000)⟩, ⟨areaIndex (2,3,8),true,(66241/200000)⟩, ⟨areaIndex (1,7,8),true,(116199/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 50, 9, 60, 67, 14],⟨areaIndex (3,5,8),true,(115733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[4, 50, 53, 13, 90, 5, 87],⟨areaIndex (0,2,7),true,(5297/40000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 52],⟨areaIndex (1,3,5),true,(139133/200000)⟩⟩, .regular ⟨.polynomial 20,[11, 53],⟨areaIndex (2,3,5),true,(139133/200000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 88, 76],⟨areaIndex (0,1,3),true,(169269/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 89, 71],⟨areaIndex (0,2,3),true,(12737/40000)⟩⟩,
   .regular ⟨.polynomial 23,[35, 86, 5],⟨areaIndex (0,3,5),true,(80297/250000)⟩⟩, .regular ⟨.polynomial 24,[87, 9, 57],⟨areaIndex (0,5,7),true,(11383/40000)⟩⟩,
   .regular ⟨.polynomial 25,[71, 15, 60],⟨areaIndex (2,4,9),true,(6009/20000)⟩⟩, .regular ⟨.polynomial 26,[69, 18, 59],⟨areaIndex (2,5,7),true,(303757/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 62, 59],⟨areaIndex (4,8,9),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 28,[104, 7, 29, 88, 58],⟨areaIndex (1,2,5),true,(6477/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(6477/62500)⟩, ⟨areaIndex (4,8,9),true,(12039/40000)⟩, ⟨areaIndex (2,5,7),true,(303757/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(6009/20000)⟩, ⟨areaIndex (0,5,7),true,(11383/40000)⟩, ⟨areaIndex (0,3,5),true,(80297/250000)⟩,
   ⟨areaIndex (0,2,3),true,(12737/40000)⟩, ⟨areaIndex (0,1,3),true,(169269/500000)⟩, ⟨areaIndex (2,3,5),true,(139133/200000)⟩,
   ⟨areaIndex (1,3,5),true,(139133/200000)⟩, ⟨areaIndex (0,2,7),true,(5297/40000)⟩, ⟨areaIndex (3,5,8),true,(115733/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[6, 2, 30, 78, 29],⟨areaIndex (0,2,7),true,(8453/62500)⟩⟩, .regular ⟨.polynomial 30,[7, 73, 31, 23, 30],⟨areaIndex (0,2,8),true,(134531/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[32, 5, 100, 35, 60],⟨areaIndex (2,5,9),true,(129091/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 87, 99, 12, 63],⟨areaIndex (3,5,7),true,(118949/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[105, 75, 99, 84, 36],⟨areaIndex (0,3,4),true,(151447/1000000)⟩⟩, .regular ⟨.polynomial 2,[106, 6, 99, 8, 58],⟨areaIndex (2,4,8),true,(147033/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 68, 78, 2, 33],⟨areaIndex (3,5,8),true,(58161/500000)⟩⟩, .regular ⟨.polynomial 5,[87, 11, 78, 6, 40, 103, 36],⟨areaIndex (0,4,7),true,(134457/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[38, 92, 10, 15, 12, 97, 59],⟨areaIndex (0,2,7),true,(78393/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 11, 93, 39, 105, 9, 38],⟨areaIndex (0,1,7),true,(15261/100000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 82, 22, 40, 104, 18, 42],⟨areaIndex (0,3,8),true,(155531/1000000)⟩⟩, .regular ⟨.polynomial 35,[105, 8, 12, 41, 46, 83, 43],⟨areaIndex (0,8,9),true,(172603/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(172603/1000000)⟩, ⟨areaIndex (0,3,8),true,(155531/1000000)⟩, ⟨areaIndex (0,1,7),true,(15261/100000)⟩,
   ⟨areaIndex (0,2,7),true,(78393/500000)⟩, ⟨areaIndex (0,4,7),true,(134457/1000000)⟩, ⟨areaIndex (3,5,8),true,(58161/500000)⟩,
   ⟨areaIndex (2,4,8),true,(147033/1000000)⟩, ⟨areaIndex (0,3,4),true,(151447/1000000)⟩, ⟨areaIndex (3,5,7),true,(118949/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(129091/1000000)⟩, ⟨areaIndex (0,2,8),true,(134531/1000000)⟩, ⟨areaIndex (0,2,7),true,(8453/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[101, 37, 21, 87, 12, 82, 41],⟨areaIndex (1,4,7),true,(96189/1000000)⟩⟩, .regular ⟨.polynomial 8,[20, 78, 22, 107, 116, 25, 69],⟨areaIndex (1,4,8),true,(15239/125000)⟩⟩,
   .regular ⟨.polynomial 37,[115, 75, 108, 33, 12, 78, 27],⟨areaIndex (0,7,9),true,(54311/500000)⟩⟩, .regular ⟨.polynomial 9,[5, 111, 99],⟨areaIndex (0,1,3),true,(33861/100000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 112, 94],⟨areaIndex (0,2,3),true,(171393/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 109, 10],⟨areaIndex (0,3,5),true,(364853/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 3, 82],⟨areaIndex (0,4,9),true,(336079/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 100, 84],⟨areaIndex (1,4,5),true,(38489/125000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 92, 85],⟨areaIndex (2,4,5),true,(333033/1000000)⟩⟩, .regular ⟨.polynomial 15,[24],⟨areaIndex (2,4,5),false,(13991/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[82, 106, 118, 12, 52, 22, 51],⟨areaIndex (2,5,7),false,(650043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[83, 107, 119, 13, 5, 32],⟨areaIndex (3,5,7),true,(124057/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(124057/1000000)⟩, ⟨areaIndex (2,5,7),false,(650043/1000000)⟩, ⟨areaIndex (2,4,5),false,(13991/20000)⟩,
   ⟨areaIndex (2,4,5),true,(333033/1000000)⟩, ⟨areaIndex (1,4,5),true,(38489/125000)⟩, ⟨areaIndex (0,4,9),true,(336079/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(364853/1000000)⟩, ⟨areaIndex (0,2,3),true,(171393/500000)⟩, ⟨areaIndex (0,1,3),true,(33861/100000)⟩,
   ⟨areaIndex (0,7,9),true,(54311/500000)⟩, ⟨areaIndex (1,4,8),true,(15239/125000)⟩, ⟨areaIndex (1,4,7),true,(96189/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[84, 108, 120, 14, 119, 4, 95],⟨areaIndex (4,5,7),true,(139897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[80, 91, 10, 121, 119, 37, 26],⟨areaIndex (4,7,8),true,(121237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[80, 91, 118, 120, 9, 106, 34],⟨areaIndex (2,3,8),true,(168293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[81, 92, 119, 121, 18, 102, 29],⟨areaIndex (2,7,8),true,(62953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[82, 93, 120, 122, 124, 98, 4],⟨areaIndex (3,7,8),true,(48361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[81, 99, 16, 113, 116, 106, 32],⟨areaIndex (2,7,9),true,(29231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[59, 6, 32, 108, 135, 14, 133],⟨areaIndex (0,1,7),true,(35051/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[60, 24, 103, 4, 14, 61],⟨areaIndex (0,2,8),true,(34671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[80, 96, 2, 107, 0, 126, 20],⟨areaIndex (0,7,8),true,(1383/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[10, 95, 5, 105, 11, 108],⟨areaIndex (2,4,8),false,(1519/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 96, 6, 106, 114, 105, 104],⟨areaIndex (3,4,8),true,(11961/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 97, 7, 107, 43, 11],⟨areaIndex (3,5,8),true,(4691/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(4691/40000)⟩, ⟨areaIndex (3,4,8),true,(11961/100000)⟩, ⟨areaIndex (2,4,8),false,(1519/3125)⟩,
   ⟨areaIndex (0,7,8),true,(1383/12500)⟩, ⟨areaIndex (0,2,8),true,(34671/250000)⟩, ⟨areaIndex (0,1,7),true,(35051/200000)⟩,
   ⟨areaIndex (2,7,9),true,(29231/250000)⟩, ⟨areaIndex (3,7,8),true,(48361/500000)⟩, ⟨areaIndex (2,7,8),true,(62953/500000)⟩,
   ⟨areaIndex (2,3,8),true,(168293/500000)⟩, ⟨areaIndex (4,7,8),true,(121237/1000000)⟩, ⟨areaIndex (4,5,7),true,(139897/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[7, 98],⟨areaIndex (1,3,5),true,(174143/250000)⟩⟩, .regular ⟨.polynomial 20,[8, 99],⟨areaIndex (2,3,5),true,(174143/250000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 134, 122],⟨areaIndex (0,1,3),true,(72251/200000)⟩⟩, .regular ⟨.polynomial 23,[28, 131, 3],⟨areaIndex (0,3,5),true,(182903/500000)⟩⟩,
   .regular ⟨.polynomial 24,[132, 7, 102],⟨areaIndex (0,5,7),true,(927/3125)⟩⟩, .regular ⟨.polynomial 25,[116, 11, 105],⟨areaIndex (2,4,9),true,(75731/250000)⟩⟩,
   .regular ⟨.polynomial 26,[114, 14, 104],⟨areaIndex (2,5,7),true,(155953/500000)⟩⟩, .regular ⟨.polynomial 27,[17, 107, 104],⟨areaIndex (4,8,9),true,(307237/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[149, 6, 74, 133, 103],⟨areaIndex (1,2,5),true,(6483/62500)⟩⟩, .regular ⟨.polynomial 31,[75, 3, 143, 24, 103],⟨areaIndex (2,5,9),true,(131001/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 130, 142, 9, 106],⟨areaIndex (3,5,7),true,(62137/500000)⟩⟩, .regular ⟨.polynomial 32,[148, 118, 142, 127, 25],⟨areaIndex (0,3,4),true,(156091/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(156091/1000000)⟩, ⟨areaIndex (3,5,7),true,(62137/500000)⟩, ⟨areaIndex (2,5,9),true,(131001/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(6483/62500)⟩, ⟨areaIndex (4,8,9),true,(307237/1000000)⟩, ⟨areaIndex (2,5,7),true,(155953/500000)⟩,
   ⟨areaIndex (2,4,9),true,(75731/250000)⟩, ⟨areaIndex (0,5,7),true,(927/3125)⟩, ⟨areaIndex (0,3,5),true,(182903/500000)⟩,
   ⟨areaIndex (0,1,3),true,(72251/200000)⟩, ⟨areaIndex (2,3,5),true,(174143/250000)⟩, ⟨areaIndex (1,3,5),true,(174143/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 2,[149, 4, 142, 6, 101],⟨areaIndex (2,4,8),true,(149693/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 111, 121, 2, 26],⟨areaIndex (3,5,8),true,(29359/250000)⟩⟩,
   .regular ⟨.polynomial 5,[130, 9, 121, 41, 29, 146, 79],⟨areaIndex (0,4,7),true,(4421/31250)⟩⟩, .regular ⟨.polynomial 7,[81, 135, 8, 12, 10, 140, 102],⟨areaIndex (0,2,7),true,(83931/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 124, 17, 82, 146, 14, 30],⟨areaIndex (0,3,8),true,(161059/1000000)⟩⟩, .regular ⟨.polynomial 35,[147, 7, 9, 83, 34, 125, 31],⟨areaIndex (0,8,9),true,(184629/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[143, 29, 17, 129, 9, 124, 83],⟨areaIndex (1,4,7),true,(96403/1000000)⟩⟩, .regular ⟨.polynomial 8,[16, 120, 18, 149, 158, 20, 111],⟨areaIndex (1,4,8),true,(62207/500000)⟩⟩,
   .regular ⟨.polynomial 37,[157, 117, 150, 26, 24, 120, 22],⟨areaIndex (0,7,9),true,(56703/500000)⟩⟩, .regular ⟨.polynomial 10,[5, 153, 135],⟨areaIndex (0,2,3),true,(176931/500000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 150, 8],⟨areaIndex (0,3,5),true,(74299/200000)⟩⟩, .regular ⟨.polynomial 12,[8, 2, 123],⟨areaIndex (0,4,9),true,(173939/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(173939/500000)⟩, ⟨areaIndex (0,3,5),true,(74299/200000)⟩, ⟨areaIndex (0,2,3),true,(176931/500000)⟩,
   ⟨areaIndex (0,7,9),true,(56703/500000)⟩, ⟨areaIndex (1,4,8),true,(62207/500000)⟩, ⟨areaIndex (1,4,7),true,(96403/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(184629/1000000)⟩, ⟨areaIndex (0,3,8),true,(161059/1000000)⟩, ⟨areaIndex (0,2,7),true,(83931/500000)⟩,
   ⟨areaIndex (0,4,7),true,(4421/31250)⟩, ⟨areaIndex (3,5,8),true,(29359/250000)⟩, ⟨areaIndex (2,4,8),true,(149693/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 13,[4, 141, 125],⟨areaIndex (1,4,5),true,(155207/500000)⟩⟩, .regular ⟨.polynomial 14,[12, 133, 126],⟨areaIndex (2,4,5),true,(335693/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20],⟨areaIndex (2,4,5),false,(174269/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[123, 147, 159, 32, 93, 18, 92],⟨areaIndex (2,5,7),false,(650031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[124, 148, 160, 33, 5, 27],⟨areaIndex (3,5,7),true,(6247/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[125, 149, 161, 34, 160, 4, 136],⟨areaIndex (4,5,7),true,(14019/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[121, 132, 9, 162, 160, 31, 22],⟨areaIndex (4,7,8),true,(24429/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[121, 132, 159, 161, 9, 147, 29],⟨areaIndex (2,3,8),true,(169011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[122, 133, 160, 162, 16, 143, 25],⟨areaIndex (2,7,8),true,(12821/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[123, 134, 161, 163, 165, 139, 4],⟨areaIndex (3,7,8),true,(24207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[122, 140, 15, 154, 157, 147, 28],⟨areaIndex (2,7,9),true,(117209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[100, 6, 28, 149, 176, 32, 174],⟨areaIndex (0,1,7),true,(185249/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(185249/1000000)⟩, ⟨areaIndex (2,7,9),true,(117209/1000000)⟩, ⟨areaIndex (3,7,8),true,(24207/250000)⟩,
   ⟨areaIndex (2,7,8),true,(12821/100000)⟩, ⟨areaIndex (2,3,8),true,(169011/500000)⟩, ⟨areaIndex (4,7,8),true,(24429/200000)⟩,
   ⟨areaIndex (4,5,7),true,(14019/100000)⟩, ⟨areaIndex (3,5,7),true,(6247/50000)⟩, ⟨areaIndex (2,5,7),false,(650031/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(174269/250000)⟩, ⟨areaIndex (2,4,5),true,(335693/1000000)⟩, ⟨areaIndex (1,4,5),true,(155207/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[101, 22, 144, 4, 14, 102],⟨areaIndex (0,2,8),true,(140261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[121, 137, 2, 148, 0, 167, 19],⟨areaIndex (0,7,8),true,(28139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[10, 136, 5, 146, 11, 149],⟨areaIndex (2,4,8),false,(48431/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 137, 6, 147, 155, 146, 145],⟨areaIndex (3,4,8),true,(119611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 138, 7, 148, 38, 11],⟨areaIndex (3,5,8),true,(117533/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 139],⟨areaIndex (1,3,5),true,(348339/500000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 140],⟨areaIndex (2,3,5),true,(348339/500000)⟩⟩, .regular ⟨.polynomial 21,[7, 175, 163],⟨areaIndex (0,1,3),true,(371249/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[27, 172, 3],⟨areaIndex (0,3,5),true,(46449/125000)⟩⟩, .regular ⟨.polynomial 24,[173, 7, 143],⟨areaIndex (0,5,7),true,(74639/250000)⟩⟩,
   .regular ⟨.polynomial 25,[157, 11, 146],⟨areaIndex (2,4,9),true,(303209/1000000)⟩⟩, .regular ⟨.polynomial 26,[155, 14, 145],⟨areaIndex (2,5,7),true,(31421/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(31421/100000)⟩, ⟨areaIndex (2,4,9),true,(303209/1000000)⟩, ⟨areaIndex (0,5,7),true,(74639/250000)⟩,
   ⟨areaIndex (0,3,5),true,(46449/125000)⟩, ⟨areaIndex (0,1,3),true,(371249/1000000)⟩, ⟨areaIndex (2,3,5),true,(348339/500000)⟩,
   ⟨areaIndex (1,3,5),true,(348339/500000)⟩, ⟨areaIndex (3,5,8),true,(117533/1000000)⟩, ⟨areaIndex (3,4,8),true,(119611/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(48431/100000)⟩, ⟨areaIndex (0,7,8),true,(28139/250000)⟩, ⟨areaIndex (0,2,8),true,(140261/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[17, 148, 145],⟨areaIndex (4,8,9),true,(61629/200000)⟩⟩, .regular ⟨.polynomial 28,[190, 6, 115, 174, 144],⟨areaIndex (1,2,5),true,(5187/50000)⟩⟩,
   .regular ⟨.polynomial 31,[116, 3, 184, 24, 144],⟨areaIndex (2,5,9),true,(32843/250000)⟩⟩, .regular ⟨.polynomial 1,[6, 171, 183, 9, 147],⟨areaIndex (3,5,7),true,(31241/250000)⟩⟩,
   .regular ⟨.polynomial 32,[189, 159, 183, 168, 25],⟨areaIndex (0,3,4),true,(31329/200000)⟩⟩, .regular ⟨.polynomial 2,[190, 4, 183, 6, 142],⟨areaIndex (2,4,8),true,(15007/100000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 152, 162, 2, 26],⟨areaIndex (3,5,8),true,(7347/62500)⟩⟩, .regular ⟨.polynomial 5,[171, 9, 162, 39, 29, 187, 120],⟨areaIndex (0,4,7),true,(14347/100000)⟩⟩,
   .regular ⟨.polynomial 7,[122, 176, 8, 12, 10, 181, 143],⟨areaIndex (0,2,7),true,(86027/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 165, 17, 123, 187, 14, 30],⟨areaIndex (0,3,8),true,(161719/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[188, 7, 9, 124, 34, 166, 31],⟨areaIndex (0,8,9),true,(187271/1000000)⟩⟩, .regular ⟨.polynomial 36,[184, 29, 17, 170, 9, 165, 124],⟨areaIndex (1,4,7),true,(48223/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(48223/500000)⟩, ⟨areaIndex (0,8,9),true,(187271/1000000)⟩, ⟨areaIndex (0,3,8),true,(161719/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(86027/500000)⟩, ⟨areaIndex (0,4,7),true,(14347/100000)⟩, ⟨areaIndex (3,5,8),true,(7347/62500)⟩,
   ⟨areaIndex (2,4,8),true,(15007/100000)⟩, ⟨areaIndex (0,3,4),true,(31329/200000)⟩, ⟨areaIndex (3,5,7),true,(31241/250000)⟩,
   ⟨areaIndex (2,5,9),true,(32843/250000)⟩, ⟨areaIndex (1,2,5),true,(5187/50000)⟩, ⟨areaIndex (4,8,9),true,(61629/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[16, 161, 18, 190, 199, 20, 152],⟨areaIndex (1,4,8),true,(125481/1000000)⟩⟩, .regular ⟨.polynomial 37,[198, 158, 191, 26, 24, 161, 22],⟨areaIndex (0,7,9),true,(57089/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 194, 176],⟨areaIndex (0,2,3),true,(179027/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 191, 8],⟨areaIndex (0,3,5),true,(372271/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 2, 164],⟨areaIndex (0,4,9),true,(43831/125000)⟩⟩, .regular ⟨.polynomial 13,[4, 182, 166],⟨areaIndex (1,4,5),true,(311481/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 174, 167],⟨areaIndex (2,4,5),true,(33607/100000)⟩⟩, .regular ⟨.polynomial 15,[20],⟨areaIndex (2,4,5),false,(696791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[164, 188, 200, 32, 134, 18, 133],⟨areaIndex (2,5,7),false,(65003/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[165, 189, 201, 33, 5, 27],⟨areaIndex (3,5,7),true,(125043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[166, 190, 202, 34, 201, 4, 177],⟨areaIndex (4,5,7),true,(28063/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[162, 173, 9, 203, 201, 31, 22],⟨areaIndex (4,7,8),true,(122279/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(122279/1000000)⟩, ⟨areaIndex (4,5,7),true,(28063/200000)⟩, ⟨areaIndex (3,5,7),true,(125043/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(65003/100000)⟩, ⟨areaIndex (2,4,5),false,(696791/1000000)⟩, ⟨areaIndex (2,4,5),true,(33607/100000)⟩,
   ⟨areaIndex (1,4,5),true,(311481/1000000)⟩, ⟨areaIndex (0,4,9),true,(43831/125000)⟩, ⟨areaIndex (0,3,5),true,(372271/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(179027/500000)⟩, ⟨areaIndex (0,7,9),true,(57089/500000)⟩, ⟨areaIndex (1,4,8),true,(125481/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[162, 173, 200, 202, 9, 188, 29],⟨areaIndex (2,3,8),true,(169269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[163, 174, 201, 203, 16, 184, 25],⟨areaIndex (2,7,8),true,(128989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[164, 175, 202, 204, 206, 180, 4],⟨areaIndex (3,7,8),true,(2421/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[163, 181, 15, 195, 198, 188, 28],⟨areaIndex (2,7,9),true,(58621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[141, 6, 28, 190, 217, 32, 215],⟨areaIndex (0,1,7),true,(189393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[142, 22, 185, 4, 14, 143],⟨areaIndex (0,2,8),true,(2817/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[162, 178, 2, 189, 0, 208, 19],⟨areaIndex (0,7,8),true,(11301/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[10, 177, 5, 187, 11, 190],⟨areaIndex (2,4,8),false,(242053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 178, 6, 188, 37, 10],⟨areaIndex (3,5,8),true,(117563/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 179],⟨areaIndex (1,3,5),true,(69669/100000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 180],⟨areaIndex (2,3,5),true,(69669/100000)⟩⟩, .regular ⟨.polynomial 21,[6, 215, 203],⟨areaIndex (0,1,3),true,(375393/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(375393/1000000)⟩, ⟨areaIndex (2,3,5),true,(69669/100000)⟩, ⟨areaIndex (1,3,5),true,(69669/100000)⟩,
   ⟨areaIndex (3,5,8),true,(117563/1000000)⟩, ⟨areaIndex (2,4,8),false,(242053/500000)⟩, ⟨areaIndex (0,7,8),true,(11301/100000)⟩,
   ⟨areaIndex (0,2,8),true,(2817/20000)⟩, ⟨areaIndex (0,1,7),true,(189393/1000000)⟩, ⟨areaIndex (2,7,9),true,(58621/500000)⟩,
   ⟨areaIndex (3,7,8),true,(2421/25000)⟩, ⟨areaIndex (2,7,8),true,(128989/1000000)⟩, ⟨areaIndex (2,3,8),true,(169269/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[26, 212, 3],⟨areaIndex (0,3,5),true,(186141/500000)⟩⟩, .regular ⟨.polynomial 24,[213, 6, 183],⟨areaIndex (0,5,7),true,(29901/100000)⟩⟩,
   .regular ⟨.polynomial 25,[197, 10, 186],⟨areaIndex (2,4,9),true,(151621/500000)⟩⟩, .regular ⟨.polynomial 26,[195, 13, 185],⟨areaIndex (2,5,7),true,(314989/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 188, 185],⟨areaIndex (4,8,9),true,(308279/1000000)⟩⟩, .regular ⟨.polynomial 28,[230, 6, 155, 214, 184],⟨areaIndex (1,2,5),true,(103741/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[231, 3, 227, 213, 183],⟨areaIndex (1,2,4),true,(12047/125000)⟩⟩, .regular ⟨.polynomial 31,[157, 4, 225, 24, 185],⟨areaIndex (2,5,9),true,(65711/500000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 212, 224, 10, 188],⟨areaIndex (3,5,7),true,(62523/500000)⟩⟩, .regular ⟨.polynomial 32,[230, 200, 224, 209, 25],⟨areaIndex (0,3,4),true,(156709/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[231, 5, 224, 7, 183],⟨areaIndex (2,4,8),true,(1201/8000)⟩⟩, .regular ⟨.polynomial 3,[12, 193, 203, 2, 26],⟨areaIndex (3,5,8),true,(58783/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(58783/500000)⟩, ⟨areaIndex (2,4,8),true,(1201/8000)⟩, ⟨areaIndex (0,3,4),true,(156709/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(62523/500000)⟩, ⟨areaIndex (2,5,9),true,(65711/500000)⟩, ⟨areaIndex (1,2,4),true,(12047/125000)⟩,
   ⟨areaIndex (1,2,5),true,(103741/1000000)⟩, ⟨areaIndex (4,8,9),true,(308279/1000000)⟩, ⟨areaIndex (2,5,7),true,(314989/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(151621/500000)⟩, ⟨areaIndex (0,5,7),true,(29901/100000)⟩, ⟨areaIndex (0,3,5),true,(186141/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 5,[212, 10, 203, 39, 29, 228, 161],⟨areaIndex (0,4,7),true,(72039/500000)⟩⟩, .regular ⟨.polynomial 7,[163, 217, 9, 13, 11, 222, 184],⟨areaIndex (0,2,7),true,(173707/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 206, 58, 164, 228, 15, 30],⟨areaIndex (0,3,8),true,(32359/200000)⟩⟩, .regular ⟨.polynomial 35,[229, 7, 10, 165, 34, 207, 31],⟨areaIndex (0,8,9),true,(93889/500000)⟩⟩,
   .regular ⟨.polynomial 36,[225, 29, 18, 211, 10, 206, 165],⟨areaIndex (1,4,7),true,(4823/50000)⟩⟩, .regular ⟨.polynomial 37,[238, 198, 231, 25, 23, 201, 21],⟨areaIndex (0,7,9),true,(22869/200000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 234, 216],⟨areaIndex (0,2,3),true,(359707/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 231, 7],⟨areaIndex (0,3,5),true,(372361/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 2, 204],⟨areaIndex (0,4,9),true,(351423/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 213, 206],⟨areaIndex (2,4,5),true,(2689/8000)⟩⟩,
   .regular ⟨.polynomial 15,[19],⟨areaIndex (2,4,5),false,(348379/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[203, 227, 239, 30, 3, 25],⟨areaIndex (3,5,7),true,(25011/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(25011/200000)⟩, ⟨areaIndex (2,4,5),false,(348379/500000)⟩, ⟨areaIndex (2,4,5),true,(2689/8000)⟩,
   ⟨areaIndex (0,4,9),true,(351423/1000000)⟩, ⟨areaIndex (0,3,5),true,(372361/1000000)⟩, ⟨areaIndex (0,2,3),true,(359707/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(22869/200000)⟩, ⟨areaIndex (1,4,7),true,(4823/50000)⟩, ⟨areaIndex (0,8,9),true,(93889/500000)⟩,
   ⟨areaIndex (0,3,8),true,(32359/200000)⟩, ⟨areaIndex (0,2,7),true,(173707/1000000)⟩, ⟨areaIndex (0,4,7),true,(72039/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[200, 12, 236, 9, 249, 233, 18],⟨areaIndex (1,2,8),true,(47487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[200, 211, 7, 241, 239, 69, 20],⟨areaIndex (4,7,8),true,(1223/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[200, 211, 238, 240, 7, 226, 27],⟨areaIndex (2,3,8),true,(338737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[201, 212, 239, 241, 13, 222, 23],⟨areaIndex (2,7,8),true,(404/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[202, 213, 240, 242, 244, 218, 4],⟨areaIndex (3,7,8),true,(48421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[201, 219, 12, 233, 236, 226, 26],⟨areaIndex (2,7,9),true,(58623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[179, 6, 26, 228, 255, 30, 253],⟨areaIndex (0,1,7),true,(191071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[180, 19, 223, 4, 12, 181],⟨areaIndex (0,2,8),true,(3527/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[9, 217, 224, 21, 200, 183],⟨areaIndex (4,8,9),false,(665171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[201, 217, 3, 228, 1, 247, 17],⟨areaIndex (0,7,8),true,(56557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[49, 216, 6, 226, 11, 229],⟨areaIndex (2,4,8),false,(242041/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[50, 217, 7, 227, 36, 11],⟨areaIndex (3,5,8),true,(117567/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(117567/1000000)⟩, ⟨areaIndex (2,4,8),false,(242041/500000)⟩, ⟨areaIndex (0,7,8),true,(56557/500000)⟩,
   ⟨areaIndex (4,8,9),false,(665171/1000000)⟩, ⟨areaIndex (0,2,8),true,(3527/25000)⟩, ⟨areaIndex (0,1,7),true,(191071/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(58623/500000)⟩, ⟨areaIndex (3,7,8),true,(48421/500000)⟩, ⟨areaIndex (2,7,8),true,(404/3125)⟩,
   ⟨areaIndex (2,3,8),true,(338737/1000000)⟩, ⟨areaIndex (4,7,8),true,(1223/10000)⟩, ⟨areaIndex (1,2,8),true,(47487/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 217, 220, 10, 29, 11, 243],⟨areaIndex (1,2,7),true,(23437/250000)⟩⟩, .regular ⟨.polynomial 19,[8, 219],⟨areaIndex (1,3,5),true,(174173/250000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 220],⟨areaIndex (2,3,5),true,(174173/250000)⟩⟩, .regular ⟨.polynomial 21,[8, 255, 243],⟨areaIndex (0,1,3),true,(377071/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[252, 6, 222],⟨areaIndex (0,5,7),true,(149557/500000)⟩⟩, .regular ⟨.polynomial 25,[236, 11, 225],⟨areaIndex (2,4,9),true,(151623/500000)⟩⟩,
   .regular ⟨.polynomial 26,[234, 14, 224],⟨areaIndex (2,5,7),true,(3941/12500)⟩⟩, .regular ⟨.polynomial 39,[14, 229, 224],⟨areaIndex (3,8,9),true,(141421/500000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 228, 225],⟨areaIndex (4,8,9),true,(3083/10000)⟩⟩, .regular ⟨.polynomial 31,[195, 3, 263, 23, 223],⟨areaIndex (2,5,9),true,(131429/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[267, 237, 261, 246, 23],⟨areaIndex (0,3,4),true,(156717/1000000)⟩⟩, .regular ⟨.polynomial 2,[268, 2, 261, 5, 220],⟨areaIndex (2,4,8),true,(75067/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(75067/500000)⟩, ⟨areaIndex (0,3,4),true,(156717/1000000)⟩, ⟨areaIndex (2,5,9),true,(131429/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(3083/10000)⟩, ⟨areaIndex (3,8,9),true,(141421/500000)⟩, ⟨areaIndex (2,5,7),true,(3941/12500)⟩,
   ⟨areaIndex (2,4,9),true,(151623/500000)⟩, ⟨areaIndex (0,5,7),true,(149557/500000)⟩, ⟨areaIndex (0,1,3),true,(377071/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(174173/250000)⟩, ⟨areaIndex (1,3,5),true,(174173/250000)⟩, ⟨areaIndex (1,2,7),true,(23437/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 5,[248, 7, 239, 34, 26, 264, 197],⟨areaIndex (0,4,7),true,(28857/200000)⟩⟩, .regular ⟨.polynomial 7,[199, 253, 6, 9, 8, 258, 220],⟨areaIndex (0,2,7),true,(174361/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 242, 94, 200, 264, 11, 27],⟨areaIndex (0,3,8),true,(40451/250000)⟩⟩, .regular ⟨.polynomial 35,[265, 5, 6, 201, 30, 243, 28],⟨areaIndex (0,8,9),true,(1879/10000)⟩⟩,
   .regular ⟨.polynomial 37,[273, 233, 266, 22, 20, 236, 17],⟨areaIndex (0,7,9),true,(28599/250000)⟩⟩, .regular ⟨.polynomial 10,[3, 269, 251],⟨areaIndex (0,2,3),true,(360361/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 266, 18],⟨areaIndex (0,3,5),true,(372371/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 2, 239],⟨areaIndex (0,4,9),true,(351681/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 248, 241],⟨areaIndex (2,4,5),true,(168067/500000)⟩⟩, .regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(348377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[238, 262, 274, 27, 3, 20],⟨areaIndex (3,5,7),true,(1954/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[234, 245, 6, 275, 273, 103, 14],⟨areaIndex (4,7,8),true,(24461/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24461/200000)⟩, ⟨areaIndex (3,5,7),true,(1954/15625)⟩, ⟨areaIndex (2,4,5),false,(348377/500000)⟩,
   ⟨areaIndex (2,4,5),true,(168067/500000)⟩, ⟨areaIndex (0,4,9),true,(351681/1000000)⟩, ⟨areaIndex (0,3,5),true,(372371/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(360361/1000000)⟩, ⟨areaIndex (0,7,9),true,(28599/250000)⟩, ⟨areaIndex (0,8,9),true,(1879/10000)⟩,
   ⟨areaIndex (0,3,8),true,(40451/250000)⟩, ⟨areaIndex (0,2,7),true,(174361/1000000)⟩, ⟨areaIndex (0,4,7),true,(28857/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[234, 245, 272, 274, 6, 260, 21],⟨areaIndex (2,3,8),true,(5294/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[235, 246, 273, 275, 11, 256, 18],⟨areaIndex (2,7,8),true,(64697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[211, 3, 19, 260, 287, 22, 285],⟨areaIndex (0,1,7),true,(38349/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[212, 27, 255, 2, 9, 213],⟨areaIndex (0,2,8),true,(35293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[232, 248, 34, 259, 0, 278, 12],⟨areaIndex (0,7,8),true,(14143/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[80, 247, 3, 257, 7, 260],⟨areaIndex (2,4,8),false,(484079/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 282, 270],⟨areaIndex (0,1,3),true,(75549/200000)⟩⟩, .regular ⟨.polynomial 24,[279, 2, 249],⟨areaIndex (0,5,7),true,(37393/125000)⟩⟩,
   .regular ⟨.polynomial 26,[260, 6, 250],⟨areaIndex (2,5,7),true,(157697/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 253, 250],⟨areaIndex (4,8,9),true,(61661/200000)⟩⟩,
   .regular ⟨.polynomial 31,[220, 28, 288, 13, 248],⟨areaIndex (2,5,9),true,(13143/100000)⟩⟩, .regular ⟨.polynomial 32,[292, 262, 286, 271, 13],⟨areaIndex (0,3,4),true,(78359/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(78359/500000)⟩, ⟨areaIndex (2,5,9),true,(13143/100000)⟩, ⟨areaIndex (4,8,9),true,(61661/200000)⟩,
   ⟨areaIndex (2,5,7),true,(157697/500000)⟩, ⟨areaIndex (0,5,7),true,(37393/125000)⟩, ⟨areaIndex (0,1,3),true,(75549/200000)⟩,
   ⟨areaIndex (2,4,8),false,(484079/1000000)⟩, ⟨areaIndex (0,7,8),true,(14143/125000)⟩, ⟨areaIndex (0,2,8),true,(35293/250000)⟩,
   ⟨areaIndex (0,1,7),true,(38349/200000)⟩, ⟨areaIndex (2,7,8),true,(64697/500000)⟩, ⟨areaIndex (2,3,8),true,(5294/15625)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 5,[272, 4, 263, 22, 15, 288, 221],⟨areaIndex (0,4,7),true,(72181/500000)⟩⟩, .regular ⟨.polynomial 7,[223, 277, 4, 6, 5, 282, 244],⟨areaIndex (0,2,7),true,(87311/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 266, 118, 224, 288, 35, 16],⟨areaIndex (0,3,8),true,(32361/200000)⟩⟩, .regular ⟨.polynomial 35,[289, 4, 5, 225, 19, 267, 17],⟨areaIndex (0,8,9),true,(187937/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[297, 257, 290, 46, 12, 260, 10],⟨areaIndex (0,7,9),true,(57207/500000)⟩⟩, .regular ⟨.polynomial 10,[3, 293, 275],⟨areaIndex (0,2,3),true,(180311/500000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 290, 42],⟨areaIndex (0,3,5),true,(93093/250000)⟩⟩, .regular ⟨.polynomial 12,[6, 2, 263],⟨areaIndex (0,4,9),true,(10993/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[260, 284, 296, 17, 1, 42],⟨areaIndex (3,5,7),true,(125057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[256, 267, 4, 297, 295, 125, 11],⟨areaIndex (4,7,8),true,(61153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[256, 267, 294, 296, 4, 282, 43],⟨areaIndex (2,3,8),true,(338847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[257, 268, 295, 297, 9, 278, 14],⟨areaIndex (2,7,8),true,(129439/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(129439/1000000)⟩, ⟨areaIndex (2,3,8),true,(338847/1000000)⟩, ⟨areaIndex (4,7,8),true,(61153/500000)⟩,
   ⟨areaIndex (3,5,7),true,(125057/1000000)⟩, ⟨areaIndex (0,4,9),true,(10993/31250)⟩, ⟨areaIndex (0,3,5),true,(93093/250000)⟩,
   ⟨areaIndex (0,2,3),true,(180311/500000)⟩, ⟨areaIndex (0,7,9),true,(57207/500000)⟩, ⟨areaIndex (0,8,9),true,(187937/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(32361/200000)⟩, ⟨areaIndex (0,2,7),true,(87311/500000)⟩, ⟨areaIndex (0,4,7),true,(72181/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[233, 3, 15, 282, 309, 17, 307],⟨areaIndex (0,1,7),true,(38403/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[234, 49, 277, 2, 7, 235],⟨areaIndex (0,2,8),true,(17651/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[254, 270, 56, 281, 0, 300, 10],⟨areaIndex (0,7,8),true,(22631/200000)⟩⟩, .regular ⟨.polynomial 21,[2, 303, 291],⟨areaIndex (0,1,3),true,(75603/200000)⟩⟩,
   .regular ⟨.polynomial 24,[300, 1, 270],⟨areaIndex (0,5,7),true,(59831/200000)⟩⟩, .regular ⟨.polynomial 26,[281, 5, 271],⟨areaIndex (2,5,7),true,(315439/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 274, 271],⟨areaIndex (4,8,9),true,(154153/500000)⟩⟩, .regular ⟨.polynomial 7,[241, 295, 1, 3, 2, 300, 262],⟨areaIndex (0,2,7),true,(87363/500000)⟩⟩,
   .regular ⟨.polynomial 35,[306, 21, 1, 242, 12, 284, 34],⟨areaIndex (0,8,9),true,(3759/20000)⟩⟩, .regular ⟨.polynomial 10,[1, 309, 291],⟨areaIndex (0,2,3),true,(180363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[268, 279, 306, 308, 0, 294, 55],⟨areaIndex (2,3,8),true,(338859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[269, 280, 307, 309, 3, 290, 5],⟨areaIndex (2,7,8),true,(129457/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(129457/1000000)⟩, ⟨areaIndex (2,3,8),true,(338859/1000000)⟩, ⟨areaIndex (0,2,3),true,(180363/500000)⟩,
   ⟨areaIndex (0,8,9),true,(3759/20000)⟩, ⟨areaIndex (0,2,7),true,(87363/500000)⟩, ⟨areaIndex (4,8,9),true,(154153/500000)⟩,
   ⟨areaIndex (2,5,7),true,(315439/1000000)⟩, ⟨areaIndex (0,5,7),true,(59831/200000)⟩, ⟨areaIndex (0,1,3),true,(75603/200000)⟩,
   ⟨areaIndex (0,7,8),true,(22631/200000)⟩, ⟨areaIndex (0,2,8),true,(17651/125000)⟩, ⟨areaIndex (0,1,7),true,(38403/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[245, 15, 6, 294, 321, 8, 319],⟨areaIndex (0,1,7),true,(192123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[246, 61, 289, 2, 3, 247],⟨areaIndex (0,2,8),true,(70611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[266, 282, 68, 293, 0, 312, 5],⟨areaIndex (0,7,8),true,(56579/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 315, 303],⟨areaIndex (0,1,3),true,(378123/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[312, 1, 282],⟨areaIndex (0,5,7),true,(149579/500000)⟩⟩, .regular ⟨.polynomial 26,[293, 5, 283],⟨areaIndex (2,5,7),true,(315457/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[252, 306, 0, 2, 1, 311, 273],⟨areaIndex (0,2,7),true,(10923/62500)⟩⟩, .regular ⟨.polynomial 10,[0, 319, 301],⟨areaIndex (0,2,3),true,(5637/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[278, 289, 316, 318, 0, 304, 65],⟨areaIndex (2,3,8),true,(67773/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[254, 69, 297, 0, 1, 255],⟨areaIndex (0,2,8),true,(141229/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[327, 287, 320, 76, 0, 290, 40],⟨areaIndex (0,7,9),true,(4577/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(4577/40000)⟩, ⟨areaIndex (0,2,8),true,(141229/1000000)⟩, ⟨areaIndex (2,3,8),true,(67773/200000)⟩,
   ⟨areaIndex (0,2,3),true,(5637/15625)⟩, ⟨areaIndex (0,2,7),true,(10923/62500)⟩, ⟨areaIndex (2,5,7),true,(315457/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(149579/500000)⟩, ⟨areaIndex (0,1,3),true,(378123/1000000)⟩, ⟨areaIndex (0,7,8),true,(56579/500000)⟩,
   ⟨areaIndex (0,2,8),true,(70611/500000)⟩, ⟨areaIndex (0,1,7),true,(192123/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(93093/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(4577/40000)⟩,
   ⟨areaIndex (1,2,7),true,(23437/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(117567/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(141421/500000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmpStage0
