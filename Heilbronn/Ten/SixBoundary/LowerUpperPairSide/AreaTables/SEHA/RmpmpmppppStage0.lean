module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((143301/1000000),(397021/500000)), ((21133/200000),(645551/1000000)), ((269197/1000000),(434453/500000)), ((71/100),(1)), ((119863/1000000),(147893/250000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(53004049/62500000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,5,9),false,(47841560127/50000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(163721897/250000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(136347344881/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (53004049/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47841560127/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (163721897/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (136347344881/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,5,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,3,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 2 5 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 1 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 0 3 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 4 2 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 7 2 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 8 1 2 5 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 1 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 0 2 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 9 2 3 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,5,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[(3,8,9),(5,8,9)]), ((-1023/1000),[(3,8,9)]), ((1023/1000),[(3,5,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[(0,4,9),(2,4,9)]), ((20164/15625),[(0,4,9)]), ((20164/15625),[(0,2,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 0)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,1,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,1,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,3,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,3,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,3,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,3,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,4,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (2,5,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 3 5 7 8 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 5 0 7 8 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 7 1 2 5 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 3 8 1 2 4 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 4 8 0 1 2 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 7 9 2 4 5 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,5,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (1,3,4,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (3,7,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (4,7,8,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (5,7,8,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def terms70 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms71 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms72 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation73 : Relation := .plucker ⟨2,1,4,8,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 4 5 7 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (4,8,9) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (5,8,9) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 5 1 3 8 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (2,3,8,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (2,5,7,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def terms87 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms88 : SignedPoly := [((-1),[(4,5,8),(5,7,8)]), ((-1023/1000),[(4,5,8)]), ((1023/1000),[(4,5,7)])]

def clause88 : Clause := [(terms88.index facts).getD []]

theorem clause88_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause88).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms88 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 7) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms88,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation89 : Relation := .fan (2,3,4) 7

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨8,1,3,7,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 7 9 2 3 4 5

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 8 9 0 1 2 5

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (2,3,5,8)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (3,5,7,9)

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .fan (1,5,7) 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .fan (1,5,9) 8

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .fan (2,3,5) 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨8,0,1,5,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 3 7 1 5 8 9

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 5 9 1 2 4 8

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (3,4,5,7)

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨2,1,3,8,9⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 1 8 0 4 5 9

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 3 8 2 4 5 9

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .affine (0,3,7,9)

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .affine (1,4,5,7)

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .affine (1,4,5,8)

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .affine (1,5,8,9)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .affine (3,4,8,9)

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .affine (3,5,8,9)

def clause117 : Clause := [(relation117.index facts false).getD []]

def terms118 : SignedPoly := [((-1),[(2,3,9),(3,7,9)]), ((1023/1000),[(2,3,9)]), ((-1023/1000),[(2,7,9)])]

def clause118 : Clause := [(terms118.index facts).getD []]

theorem clause118_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause118).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms118 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 7) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms118,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hbox hs,
   clause37_holds S hbox hs,
   clause38_holds S hbox hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   clause70_holds S hbox hs,
   clause71_holds S hs,
   clause72_holds S hs,
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   clause87_holds S hs,
   clause88_holds S hs,
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   clause118_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 11],⟨areaIndex (2,7,8),false,(49643/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 33, 27],⟨areaIndex (3,5,8),false,(148351/250000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 28, 14],⟨areaIndex (2,8,9),false,(95213/200000)⟩⟩, .regular ⟨.polynomial 2,[3, 29, 27],⟨areaIndex (5,8,9),false,(132413/200000)⟩⟩,
   .regular ⟨.polynomial 3,[61, 50, 59, 56, 13],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 4,[62, 50, 59, 57, 15],⟨areaIndex (0,2,5),true,(107359/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[46, 42, 45, 43, 11],⟨areaIndex (1,8,9),true,(204283/1000000)⟩⟩, .regular ⟨.polynomial 6,[64, 32, 1, 49, 15],⟨areaIndex (1,2,5),true,(569/5000)⟩⟩,
   .regular ⟨.polynomial 7,[40, 33, 39, 34, 10],⟨areaIndex (2,8,9),true,(209523/1000000)⟩⟩, .regular ⟨.polynomial 8,[63, 34, 54, 1, 12],⟨areaIndex (0,2,5),true,(74997/500000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 22, 55, 36, 10],⟨areaIndex (0,5,8),true,(2509/20000)⟩⟩, .regular ⟨.polynomial 10,[3, 23, 47, 37, 11],⟨areaIndex (1,5,8),true,(113543/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(113543/1000000)⟩, ⟨areaIndex (0,5,8),true,(2509/20000)⟩, ⟨areaIndex (0,2,5),true,(74997/500000)⟩,
   ⟨areaIndex (2,8,9),true,(209523/1000000)⟩, ⟨areaIndex (1,2,5),true,(569/5000)⟩, ⟨areaIndex (1,8,9),true,(204283/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(107359/1000000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (5,8,9),false,(132413/200000)⟩,
   ⟨areaIndex (2,8,9),false,(95213/200000)⟩, ⟨areaIndex (3,5,8),false,(148351/250000)⟩, ⟨areaIndex (2,7,8),false,(49643/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[42, 33, 37, 35, 14],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 12,[47, 25, 39, 34, 13],⟨areaIndex (3,5,8),true,(238513/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[67, 25, 58, 5, 13],⟨areaIndex (0,8,9),true,(113347/1000000)⟩⟩, .regular ⟨.polynomial 14,[43, 27, 41, 30, 12],⟨areaIndex (4,5,8),true,(54503/500000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 41, 61, 58, 19],⟨areaIndex (0,2,9),true,(70951/500000)⟩⟩, .regular ⟨.polynomial 16,[62, 28, 2, 30, 13],⟨areaIndex (0,7,9),true,(113407/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[60, 36, 11, 49, 15],⟨areaIndex (1,3,9),true,(9441/100000)⟩⟩, .regular ⟨.polynomial 18,[45, 0, 31, 62, 44, 59, 24],⟨areaIndex (2,8,9),true,(11531/50000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 25, 46, 1, 32, 63, 45],⟨areaIndex (1,3,8),false,(629191/1000000)⟩⟩, .regular ⟨.polynomial 19,[77, 48, 62, 11, 72, 13, 23],⟨areaIndex (0,1,7),true,(53021/500000)⟩⟩,
   .regular ⟨.polynomial 20,[72, 47, 40, 12, 71, 48, 24],⟨areaIndex (0,8,9),true,(137079/1000000)⟩⟩, .regular ⟨.polynomial 21,[49, 45, 35, 58, 3, 46, 23],⟨areaIndex (3,4,8),true,(5091/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(5091/40000)⟩, ⟨areaIndex (0,8,9),true,(137079/1000000)⟩, ⟨areaIndex (0,1,7),true,(53021/500000)⟩,
   ⟨areaIndex (1,3,8),false,(629191/1000000)⟩, ⟨areaIndex (2,8,9),true,(11531/50000)⟩, ⟨areaIndex (1,3,9),true,(9441/100000)⟩,
   ⟨areaIndex (0,7,9),true,(113407/1000000)⟩, ⟨areaIndex (0,2,9),true,(70951/500000)⟩, ⟨areaIndex (4,5,8),true,(54503/500000)⟩,
   ⟨areaIndex (0,8,9),true,(113347/1000000)⟩, ⟨areaIndex (3,5,8),true,(238513/1000000)⟩, ⟨areaIndex (4,5,9),true,(93731/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[50, 43, 36, 57, 49, 44, 21],⟨areaIndex (3,5,7),true,(52061/250000)⟩⟩, .regular ⟨.polynomial 23,[17, 40, 50, 63, 67, 9, 28],⟨areaIndex (2,4,8),true,(111231/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[80, 37, 62, 70, 21, 40, 32],⟨areaIndex (1,7,8),true,(23501/250000)⟩⟩, .regular ⟨.polynomial 25,[17, 38, 52, 71, 10, 41, 33],⟨areaIndex (2,7,8),true,(4167/40000)⟩⟩,
   .regular ⟨.polynomial 26,[62, 39, 54, 47, 60, 41, 26],⟨areaIndex (2,7,9),true,(83533/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 80, 70],⟨areaIndex (0,1,3),true,(146021/500000)⟩⟩,
   .regular ⟨.polynomial 28,[80, 77, 6],⟨areaIndex (0,3,4),true,(12531/40000)⟩⟩, .regular ⟨.polynomial 29,[20, 75, 45],⟨areaIndex (0,5,7),true,(6229/20000)⟩⟩,
   .regular ⟨.polynomial 30,[73, 5, 52],⟨areaIndex (1,3,8),true,(70001/250000)⟩⟩, .regular ⟨.polynomial 31,[66, 5, 53],⟨areaIndex (2,3,8),true,(11607/40000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 60, 18],⟨areaIndex (2,4,5),true,(313237/1000000)⟩⟩, .regular ⟨.polynomial 33,[64, 6, 51],⟨areaIndex (2,4,9),true,(176533/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(176533/500000)⟩, ⟨areaIndex (2,4,5),true,(313237/1000000)⟩, ⟨areaIndex (2,3,8),true,(11607/40000)⟩,
   ⟨areaIndex (1,3,8),true,(70001/250000)⟩, ⟨areaIndex (0,5,7),true,(6229/20000)⟩, ⟨areaIndex (0,3,4),true,(12531/40000)⟩,
   ⟨areaIndex (0,1,3),true,(146021/500000)⟩, ⟨areaIndex (2,7,9),true,(83533/500000)⟩, ⟨areaIndex (2,7,8),true,(4167/40000)⟩,
   ⟨areaIndex (1,7,8),true,(23501/250000)⟩, ⟨areaIndex (2,4,8),true,(111231/1000000)⟩, ⟨areaIndex (3,5,7),true,(52061/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[62, 8, 50],⟨areaIndex (2,5,7),true,(11607/40000)⟩⟩, .regular ⟨.polynomial 35,[63, 37, 17],⟨areaIndex (5,8,9),false,(104889/200000)⟩⟩,
   .regular ⟨.polynomial 36,[8],⟨areaIndex (0,3,4),false,(353979/500000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (2,4,9),false,(686763/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (2,4,5),false,(323467/500000)⟩⟩, .regular ⟨.polynomial 38,[66],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 39 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [60, 21] ⟨areaIndex (1,3,9),true,(53701/500000)⟩, .support 40 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [61, 5] ⟨areaIndex (3,5,9),true,(135969/1000000)⟩,
   .regular ⟨.polynomial 41,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 42,[10],⟨areaIndex (2,3,4),false,(686763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[52, 59, 28, 14, 103, 38, 88],⟨areaIndex (1,2,7),true,(299/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[53, 60, 29, 15, 16, 70, 69],⟨areaIndex (3,4,7),true,(4651/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4651/40000)⟩, ⟨areaIndex (1,2,7),true,(299/3125)⟩, ⟨areaIndex (2,3,4),false,(686763/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(135969/1000000)⟩, ⟨areaIndex (1,3,9),true,(53701/500000)⟩,
   ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(323467/500000)⟩, ⟨areaIndex (2,4,9),false,(686763/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(353979/500000)⟩, ⟨areaIndex (5,8,9),false,(104889/200000)⟩, ⟨areaIndex (2,5,7),true,(11607/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[54, 60, 25, 37, 105, 40, 90],⟨areaIndex (1,2,8),true,(96239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[55, 61, 26, 38, 18, 72, 71],⟨areaIndex (3,4,8),true,(81413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[55, 36, 38, 17, 92, 81, 75],⟨areaIndex (2,8,9),true,(32869/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[55, 35, 39, 89, 4, 80, 14],⟨areaIndex (2,7,8),true,(114131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 4, 81, 85, 3, 19, 90],⟨areaIndex (1,7,8),true,(14859/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 28, 16, 86, 110, 23, 107],⟨areaIndex (0,1,7),true,(156679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 40, 80, 20, 9],⟨areaIndex (2,3,8),false,(575487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[10, 41, 81, 21, 10],⟨areaIndex (3,5,8),false,(20953/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[11, 42, 82, 22, 56, 12],⟨areaIndex (5,8,9),false,(475847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,9, true⟩,[2, 77, 5, 90, 58, 54],⟨areaIndex (2,7,9),false,(411489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[17, 42, 84, 32, 115, 113, 112],⟨areaIndex (0,1,8),true,(59869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[59, 71, 8, 85, 102, 64, 16],⟨areaIndex (1,3,8),false,(513463/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(513463/1000000)⟩, ⟨areaIndex (0,1,8),true,(59869/500000)⟩, ⟨areaIndex (2,7,9),false,(411489/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(475847/1000000)⟩, ⟨areaIndex (3,5,8),false,(20953/40000)⟩, ⟨areaIndex (2,3,8),false,(575487/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(156679/1000000)⟩, ⟨areaIndex (1,7,8),true,(14859/125000)⟩, ⟨areaIndex (2,7,8),true,(114131/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(32869/125000)⟩, ⟨areaIndex (3,4,8),true,(81413/500000)⟩, ⟨areaIndex (1,2,8),true,(96239/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[60, 72, 9, 86, 15, 91],⟨areaIndex (2,3,8),false,(9979/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[61, 73, 10, 87, 20, 25],⟨areaIndex (2,4,8),false,(162221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[62, 74, 11, 88, 96, 18],⟨areaIndex (3,5,8),true,(9729/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[63, 75, 12, 89, 28, 50],⟨areaIndex (4,5,8),true,(7083/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,9, false⟩,[7, 75, 77, 78, 109, 41],⟨areaIndex (0,7,9),true,(81213/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,1,2, false⟩,[8, 76, 78, 79, 57, 16, 107],⟨areaIndex (1,2,7),true,(48849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,2,9, false⟩,[9, 77, 79, 80, 91, 15],⟨areaIndex (2,7,9),true,(187027/1000000)⟩⟩, .support 43 ⟨areaIndex (0,4,9), areaIndex (2,4,9), areaIndex (0,2,4), (20164/15625)⟩ [113, 27] ⟨areaIndex (0,2,4),true,(162337/500000)⟩,
   .regular ⟨.polynomial 44,[15, 79],⟨areaIndex (1,5,9),true,(359361/500000)⟩⟩, .regular ⟨.polynomial 0,[17, 80],⟨areaIndex (2,5,9),true,(713981/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 121, 111],⟨areaIndex (0,1,3),true,(342679/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 118, 109],⟨areaIndex (0,1,4),true,(152869/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(152869/500000)⟩, ⟨areaIndex (0,1,3),true,(342679/1000000)⟩, ⟨areaIndex (2,5,9),true,(713981/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(359361/500000)⟩, ⟨areaIndex (0,2,4),true,(162337/500000)⟩, ⟨areaIndex (2,7,9),true,(187027/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(48849/500000)⟩, ⟨areaIndex (0,7,9),true,(81213/500000)⟩, ⟨areaIndex (4,5,8),true,(7083/62500)⟩,
   ⟨areaIndex (3,5,8),true,(9729/40000)⟩, ⟨areaIndex (2,4,8),false,(162221/500000)⟩, ⟨areaIndex (2,3,8),false,(9979/20000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[122, 119, 22],⟨areaIndex (0,3,4),true,(174413/500000)⟩⟩, .regular ⟨.polynomial 48,[123, 62, 10],⟨areaIndex (0,3,5),true,(18467/40000)⟩⟩,
   .regular ⟨.polynomial 49,[115, 21, 94],⟨areaIndex (1,3,8),true,(38109/125000)⟩⟩, .regular ⟨.polynomial 50,[108, 23, 95],⟨areaIndex (2,3,8),true,(300131/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[50, 102, 12],⟨areaIndex (2,4,5),true,(317559/1000000)⟩⟩, .regular ⟨.polynomial 52,[106, 10, 93],⟨areaIndex (2,4,9),true,(373027/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[78, 11, 91],⟨areaIndex (2,5,7),false,(284019/500000)⟩⟩, .regular ⟨.polynomial 3,[136, 125, 7, 62, 88],⟨areaIndex (0,1,9),true,(15303/125000)⟩⟩,
   .regular ⟨.polynomial 54,[137, 2, 12, 122, 88],⟨areaIndex (1,2,4),true,(99079/1000000)⟩⟩, .regular ⟨.polynomial 6,[138, 11, 71, 123, 89],⟨areaIndex (1,2,5),true,(30673/250000)⟩⟩,
   .regular ⟨.polynomial 55,[130, 104, 128, 105, 43],⟨areaIndex (4,5,9),true,(103383/1000000)⟩⟩, .regular ⟨.polynomial 8,[137, 13, 128, 1, 86],⟨areaIndex (0,2,5),true,(31677/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(31677/200000)⟩, ⟨areaIndex (4,5,9),true,(103383/1000000)⟩, ⟨areaIndex (1,2,5),true,(30673/250000)⟩,
   ⟨areaIndex (1,2,4),true,(99079/1000000)⟩, ⟨areaIndex (0,1,9),true,(15303/125000)⟩, ⟨areaIndex (2,5,7),false,(284019/500000)⟩,
   ⟨areaIndex (2,4,9),true,(373027/1000000)⟩, ⟨areaIndex (2,4,5),true,(317559/1000000)⟩, ⟨areaIndex (2,3,8),true,(300131/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(38109/125000)⟩, ⟨areaIndex (0,3,5),true,(18467/40000)⟩, ⟨areaIndex (0,3,4),true,(174413/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[0, 96, 129, 110, 84],⟨areaIndex (0,5,8),true,(128211/1000000)⟩⟩, .regular ⟨.polynomial 56,[88, 44, 3, 2, 15],⟨areaIndex (1,4,5),false,(424607/500000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 98, 17, 112, 86],⟨areaIndex (1,5,8),true,(119179/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 43, 17, 110, 42],⟨areaIndex (4,5,9),true,(60407/500000)⟩⟩,
   .regular ⟨.polynomial 57,[121, 99, 21, 108, 87],⟨areaIndex (3,7,9),true,(104919/1000000)⟩⟩, .regular ⟨.polynomial 14,[63, 101, 115, 104, 86],⟨areaIndex (4,5,8),true,(11969/100000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 20, 135, 132, 93],⟨areaIndex (0,2,9),true,(31761/200000)⟩⟩, .regular ⟨.polynomial 58,[137, 104, 26, 3, 97],⟨areaIndex (4,7,9),true,(95627/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[103, 18, 104, 143, 105, 142, 99],⟨areaIndex (5,7,8),true,(49249/500000)⟩⟩, .regular ⟨.polynomial 60,[137, 23, 104, 9, 28, 119, 14],⟨areaIndex (0,8,9),true,(169417/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 5, 24, 135, 136, 69, 97],⟨areaIndex (2,3,7),true,(103089/1000000)⟩⟩, .regular ⟨.polynomial 22,[121, 6, 107, 0, 25, 115, 92],⟨areaIndex (3,5,7),true,(220389/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(220389/1000000)⟩, ⟨areaIndex (2,3,7),true,(103089/1000000)⟩, ⟨areaIndex (0,8,9),true,(169417/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(49249/500000)⟩, ⟨areaIndex (4,7,9),true,(95627/1000000)⟩, ⟨areaIndex (0,2,9),true,(31761/200000)⟩,
   ⟨areaIndex (4,5,8),true,(11969/100000)⟩, ⟨areaIndex (3,7,9),true,(104919/1000000)⟩, ⟨areaIndex (4,5,9),true,(60407/500000)⟩,
   ⟨areaIndex (1,5,8),true,(119179/1000000)⟩, ⟨areaIndex (1,4,5),false,(424607/500000)⟩, ⟨areaIndex (0,5,8),true,(128211/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[15, 116, 125, 21, 30, 46, 35],⟨areaIndex (1,4,7),true,(4287/40000)⟩⟩, .regular ⟨.polynomial 63,[154, 112, 139, 144, 6, 135, 35],⟨areaIndex (0,1,9),true,(152153/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 113, 28, 136, 140, 8, 101],⟨areaIndex (2,4,8),true,(29201/250000)⟩⟩, .regular ⟨.polynomial 26,[133, 110, 125, 10, 23, 112, 41],⟨areaIndex (3,5,8),true,(124197/500000)⟩⟩,
   .regular ⟨.polynomial 26,[134, 111, 126, 11, 24, 113, 44],⟨areaIndex (2,7,9),true,(1561/8000)⟩⟩, .regular ⟨.polynomial 64,[24, 112, 127, 9, 2, 114, 43],⟨areaIndex (4,5,8),true,(59891/500000)⟩⟩,
   .regular ⟨.polynomial 65,[148, 108, 60],⟨areaIndex (0,4,5),false,(492137/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 147, 10],⟨areaIndex (0,5,7),true,(319709/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[145, 7, 56],⟨areaIndex (1,3,4),true,(6329/20000)⟩⟩, .regular ⟨.polynomial 31,[10, 53, 125],⟨areaIndex (2,3,8),true,(15511/50000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 132, 4],⟨areaIndex (2,4,5),true,(164793/500000)⟩⟩, .regular ⟨.polynomial 33,[136, 6, 15],⟨areaIndex (2,4,9),true,(47969/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(47969/125000)⟩, ⟨areaIndex (2,4,5),true,(164793/500000)⟩, ⟨areaIndex (2,3,8),true,(15511/50000)⟩,
   ⟨areaIndex (1,3,4),true,(6329/20000)⟩, ⟨areaIndex (0,5,7),true,(319709/1000000)⟩, ⟨areaIndex (0,4,5),false,(492137/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(59891/500000)⟩, ⟨areaIndex (2,7,9),true,(1561/8000)⟩, ⟨areaIndex (3,5,8),true,(124197/500000)⟩,
   ⟨areaIndex (2,4,8),true,(29201/250000)⟩, ⟨areaIndex (0,1,9),true,(152153/1000000)⟩, ⟨areaIndex (1,4,7),true,(4287/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[134, 56, 15],⟨areaIndex (2,5,7),true,(305629/1000000)⟩⟩, .regular ⟨.polynomial 67,[129, 20, 120],⟨areaIndex (3,8,9),true,(290919/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[127, 18, 121],⟨areaIndex (4,8,9),true,(281627/1000000)⟩⟩, .regular ⟨.polynomial 69,[18, 124, 122],⟨areaIndex (5,8,9),true,(142249/500000)⟩⟩,
   .regular ⟨.polynomial 70,[7],⟨areaIndex (0,1,4),false,(13671/20000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,4,9),false,(335207/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (2,4,5),false,(77031/125000)⟩⟩, .regular ⟨.polynomial 38,[45],⟨areaIndex (4,5,9),false,(286019/1000000)⟩⟩,
   .support 39 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [6, 56] ⟨areaIndex (1,3,9),true,(144901/1000000)⟩, .support 40 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [7, 60] ⟨areaIndex (3,5,9),true,(77799/500000)⟩,
   .regular ⟨.polynomial 71,[15],⟨areaIndex (0,1,5),false,(492137/1000000)⟩⟩, .regular ⟨.polynomial 42,[12],⟨areaIndex (2,3,4),false,(335207/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(335207/500000)⟩, ⟨areaIndex (0,1,5),false,(492137/1000000)⟩, ⟨areaIndex (3,5,9),true,(77799/500000)⟩,
   ⟨areaIndex (1,3,9),true,(144901/1000000)⟩, ⟨areaIndex (4,5,9),false,(286019/1000000)⟩, ⟨areaIndex (2,4,5),false,(77031/125000)⟩,
   ⟨areaIndex (2,4,9),false,(335207/500000)⟩, ⟨areaIndex (0,1,4),false,(13671/20000)⟩, ⟨areaIndex (5,8,9),true,(142249/500000)⟩,
   ⟨areaIndex (4,8,9),true,(281627/1000000)⟩, ⟨areaIndex (3,8,9),true,(290919/1000000)⟩, ⟨areaIndex (2,5,7),true,(305629/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[7, 158, 167, 61, 1, 17],⟨areaIndex (0,5,8),false,(21259/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[127, 134, 56, 17, 178, 39, 163],⟨areaIndex (1,2,7),true,(98479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[128, 135, 57, 18, 49, 145, 144],⟨areaIndex (3,4,7),true,(120031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[129, 11, 29, 38, 180, 41, 165],⟨areaIndex (1,2,8),true,(19743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[130, 12, 30, 39, 51, 147, 146],⟨areaIndex (3,4,8),true,(175693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[130, 25, 38, 50, 167, 156, 55],⟨areaIndex (2,8,9),true,(284199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[40, 24, 39, 164, 4, 155, 17],⟨areaIndex (2,7,8),true,(58529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 4, 156, 32, 3, 52, 165],⟨areaIndex (1,7,8),true,(61707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[83, 32, 19, 33, 185, 57, 182],⟨areaIndex (0,1,7),true,(177133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[84, 29, 155, 23, 84],⟨areaIndex (3,5,8),false,(25189/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[85, 30, 156, 24, 16, 152, 14],⟨areaIndex (4,8,9),false,(460663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[86, 31, 157, 25, 131, 13],⟨areaIndex (5,8,9),false,(455091/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(455091/1000000)⟩, ⟨areaIndex (4,8,9),false,(460663/1000000)⟩, ⟨areaIndex (3,5,8),false,(25189/50000)⟩,
   ⟨areaIndex (0,1,7),true,(177133/1000000)⟩, ⟨areaIndex (1,7,8),true,(61707/500000)⟩, ⟨areaIndex (2,7,8),true,(58529/500000)⟩,
   ⟨areaIndex (2,8,9),true,(284199/1000000)⟩, ⟨areaIndex (3,4,8),true,(175693/1000000)⟩, ⟨areaIndex (1,2,8),true,(19743/200000)⟩,
   ⟨areaIndex (3,4,7),true,(120031/1000000)⟩, ⟨areaIndex (1,2,7),true,(98479/1000000)⟩, ⟨areaIndex (0,5,8),false,(21259/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,9, true⟩,[71, 152, 5, 37, 133, 129],⟨areaIndex (2,7,9),false,(398413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[18, 31, 159, 34, 190, 61, 187],⟨areaIndex (0,1,8),true,(7819/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[134, 22, 8, 160, 177, 139, 17],⟨areaIndex (1,3,8),false,(502329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[135, 23, 9, 161, 90, 166],⟨areaIndex (2,3,8),false,(49307/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[136, 24, 10, 162, 21, 28],⟨areaIndex (2,4,8),false,(18741/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[137, 25, 11, 163, 137],⟨areaIndex (2,8,9),false,(470567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[138, 26, 12, 164, 31, 50],⟨areaIndex (4,5,8),true,(123813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,0,5, false⟩,[7, 150, 152, 46, 18, 145],⟨areaIndex (0,5,7),false,(121461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,9, false⟩,[8, 151, 153, 47, 185, 46],⟨areaIndex (0,7,9),true,(176443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,1,2, false⟩,[9, 152, 154, 48, 59, 17, 183],⟨areaIndex (1,2,7),true,(20047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,2,9, false⟩,[10, 153, 155, 49, 72, 16],⟨areaIndex (2,7,9),true,(101991/500000)⟩⟩, .regular ⟨.polynomial 44,[15, 154],⟨areaIndex (1,5,9),true,(11301/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(11301/15625)⟩, ⟨areaIndex (2,7,9),true,(101991/500000)⟩, ⟨areaIndex (1,2,7),true,(20047/200000)⟩,
   ⟨areaIndex (0,7,9),true,(176443/1000000)⟩, ⟨areaIndex (0,5,7),false,(121461/200000)⟩, ⟨areaIndex (4,5,8),true,(123813/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(470567/1000000)⟩, ⟨areaIndex (2,4,8),false,(18741/62500)⟩, ⟨areaIndex (2,3,8),false,(49307/100000)⟩,
   ⟨areaIndex (1,3,8),false,(502329/1000000)⟩, ⟨areaIndex (0,1,8),true,(7819/62500)⟩, ⟨areaIndex (2,7,9),false,(398413/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 72,[164, 51],⟨areaIndex (2,3,5),true,(174587/250000)⟩⟩, .regular ⟨.polynomial 0,[18, 156],⟨areaIndex (2,5,9),true,(179227/250000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 197, 187],⟨areaIndex (0,1,3),true,(363133/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 194, 185],⟨areaIndex (0,1,4),true,(4861/15625)⟩⟩,
   .regular ⟨.polynomial 47,[198, 195, 23],⟨areaIndex (0,3,4),true,(361693/1000000)⟩⟩, .regular ⟨.polynomial 49,[190, 21, 169],⟨areaIndex (1,3,8),true,(154707/500000)⟩⟩,
   .regular ⟨.polynomial 50,[55, 23, 170],⟨areaIndex (2,3,8),true,(313147/1000000)⟩⟩, .regular ⟨.polynomial 51,[52, 177, 12],⟨areaIndex (2,4,5),true,(333617/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[181, 9, 60],⟨areaIndex (2,4,9),true,(392609/1000000)⟩⟩, .regular ⟨.polynomial 53,[153, 10, 166],⟨areaIndex (2,5,7),false,(551083/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[211, 8, 70, 196, 162],⟨areaIndex (1,2,5),true,(124299/1000000)⟩⟩, .regular ⟨.polynomial 73,[31, 2, 197, 56, 17],⟨areaIndex (1,2,4),true,(21089/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(21089/200000)⟩, ⟨areaIndex (1,2,5),true,(124299/1000000)⟩, ⟨areaIndex (2,5,7),false,(551083/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(392609/1000000)⟩, ⟨areaIndex (2,4,5),true,(333617/1000000)⟩, ⟨areaIndex (2,3,8),true,(313147/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(154707/500000)⟩, ⟨areaIndex (0,3,4),true,(361693/1000000)⟩, ⟨areaIndex (0,1,4),true,(4861/15625)⟩,
   ⟨areaIndex (0,1,3),true,(363133/1000000)⟩, ⟨areaIndex (2,5,9),true,(179227/250000)⟩, ⟨areaIndex (2,3,5),true,(174587/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 8,[210, 10, 201, 1, 159],⟨areaIndex (0,2,5),true,(31967/200000)⟩⟩, .regular ⟨.polynomial 9,[0, 45, 202, 183, 157],⟨areaIndex (0,5,8),true,(32431/250000)⟩⟩,
   .regular ⟨.polynomial 56,[161, 43, 3, 70, 12],⟨areaIndex (1,4,5),false,(801537/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 47, 15, 185, 159],⟨areaIndex (1,5,8),true,(30253/250000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 42, 14, 183, 115],⟨areaIndex (4,5,9),true,(130741/1000000)⟩⟩, .regular ⟨.polynomial 11,[116, 45, 15, 184, 9],⟨areaIndex (3,5,9),false,(577749/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[67, 173, 19, 182, 161],⟨areaIndex (3,7,9),true,(115051/1000000)⟩⟩, .regular ⟨.polynomial 14,[64, 51, 189, 52, 25],⟨areaIndex (4,5,8),true,(126277/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[66, 18, 209, 206, 167],⟨areaIndex (0,2,9),true,(90727/500000)⟩⟩, .regular ⟨.polynomial 58,[211, 178, 24, 4, 171],⟨areaIndex (4,7,9),true,(99541/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[212, 177, 72, 0, 35],⟨areaIndex (0,7,9),true,(88357/500000)⟩⟩, .regular ⟨.polynomial 75,[178, 15, 55, 196, 180, 68, 53],⟨areaIndex (5,7,8),true,(25487/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25487/250000)⟩, ⟨areaIndex (0,7,9),true,(88357/500000)⟩, ⟨areaIndex (4,7,9),true,(99541/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(90727/500000)⟩, ⟨areaIndex (4,5,8),true,(126277/1000000)⟩, ⟨areaIndex (3,7,9),true,(115051/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(577749/1000000)⟩, ⟨areaIndex (4,5,9),true,(130741/1000000)⟩, ⟨areaIndex (1,5,8),true,(30253/250000)⟩,
   ⟨areaIndex (1,4,5),false,(801537/1000000)⟩, ⟨areaIndex (0,5,8),true,(32431/250000)⟩, ⟨areaIndex (0,2,5),true,(31967/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 60,[212, 22, 179, 11, 1, 194, 14],⟨areaIndex (0,8,9),true,(177779/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 6, 23, 210, 211, 73, 172],⟨areaIndex (2,3,7),true,(106047/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[196, 7, 58, 0, 24, 190, 32],⟨areaIndex (3,5,7),true,(228537/1000000)⟩⟩, .regular ⟨.polynomial 62,[15, 191, 200, 21, 29, 46, 35],⟨areaIndex (1,4,7),true,(28491/250000)⟩⟩,
   .regular ⟨.polynomial 63,[229, 61, 214, 219, 7, 210, 35],⟨areaIndex (0,1,9),true,(172467/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 62, 27, 211, 215, 9, 176],⟨areaIndex (2,4,8),true,(118539/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[29, 185, 200, 11, 23, 187, 41],⟨areaIndex (3,5,8),true,(52593/200000)⟩⟩, .regular ⟨.polynomial 26,[30, 186, 201, 12, 24, 188, 45],⟨areaIndex (2,7,9),true,(41593/200000)⟩⟩,
   .regular ⟨.polynomial 64,[24, 187, 202, 10, 2, 189, 43],⟨areaIndex (4,5,8),true,(6439/50000)⟩⟩, .regular ⟨.polynomial 65,[223, 183, 61],⟨areaIndex (0,4,5),false,(118039/250000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 222, 10],⟨areaIndex (0,5,7),true,(5073/15625)⟩⟩, .regular ⟨.polynomial 66,[220, 7, 56],⟨areaIndex (1,3,4),true,(65399/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(65399/200000)⟩, ⟨areaIndex (0,5,7),true,(5073/15625)⟩, ⟨areaIndex (0,4,5),false,(118039/250000)⟩,
   ⟨areaIndex (4,5,8),true,(6439/50000)⟩, ⟨areaIndex (2,7,9),true,(41593/200000)⟩, ⟨areaIndex (3,5,8),true,(52593/200000)⟩,
   ⟨areaIndex (2,4,8),true,(118539/1000000)⟩, ⟨areaIndex (0,1,9),true,(172467/1000000)⟩, ⟨areaIndex (1,4,7),true,(28491/250000)⟩,
   ⟨areaIndex (3,5,7),true,(228537/1000000)⟩, ⟨areaIndex (2,3,7),true,(106047/1000000)⟩, ⟨areaIndex (0,8,9),true,(177779/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[10, 53, 200],⟨areaIndex (2,3,8),true,(63221/200000)⟩⟩, .regular ⟨.polynomial 32,[7, 207, 4],⟨areaIndex (2,4,5),true,(340319/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[211, 6, 16],⟨areaIndex (2,4,9),true,(200253/500000)⟩⟩, .regular ⟨.polynomial 34,[209, 56, 15],⟨areaIndex (2,5,7),true,(156003/500000)⟩⟩,
   .regular ⟨.polynomial 67,[204, 21, 195],⟨areaIndex (3,8,9),true,(301051/1000000)⟩⟩, .regular ⟨.polynomial 69,[17, 198, 196],⟨areaIndex (5,8,9),true,(71987/250000)⟩⟩,
   .regular ⟨.polynomial 70,[6],⟨areaIndex (0,1,4),false,(134601/200000)⟩⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (2,4,9),false,(659681/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (2,4,5),false,(299747/500000)⟩⟩, .regular ⟨.polynomial 38,[43],⟨areaIndex (4,5,9),false,(70773/250000)⟩⟩,
   .support 39 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [5, 55] ⟨areaIndex (1,3,9),true,(19153/125000)⟩, .support 40 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [6, 59] ⟨areaIndex (3,5,9),true,(1337/8000)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(1337/8000)⟩, ⟨areaIndex (1,3,9),true,(19153/125000)⟩, ⟨areaIndex (4,5,9),false,(70773/250000)⟩,
   ⟨areaIndex (2,4,5),false,(299747/500000)⟩, ⟨areaIndex (2,4,9),false,(659681/1000000)⟩, ⟨areaIndex (0,1,4),false,(134601/200000)⟩,
   ⟨areaIndex (5,8,9),true,(71987/250000)⟩, ⟨areaIndex (3,8,9),true,(301051/1000000)⟩, ⟨areaIndex (2,5,7),true,(156003/500000)⟩,
   ⟨areaIndex (2,4,9),true,(200253/500000)⟩, ⟨areaIndex (2,4,5),true,(340319/1000000)⟩, ⟨areaIndex (2,3,8),true,(63221/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 71,[14],⟨areaIndex (0,1,5),false,(118039/250000)⟩⟩, .regular ⟨.polynomial 42,[11],⟨areaIndex (2,3,4),false,(659681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[7, 232, 241, 60, 1, 16],⟨areaIndex (0,5,8),false,(406911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[55, 27, 239, 37, 252, 40, 53],⟨areaIndex (1,2,8),true,(49669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[202, 209, 29, 17, 47, 219, 218],⟨areaIndex (3,4,7),true,(121391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[203, 210, 30, 18, 243, 36],⟨areaIndex (4,7,9),true,(99581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[204, 12, 29, 40, 49, 221, 220],⟨areaIndex (3,4,8),true,(90453/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[204, 24, 39, 49, 241, 230, 53],⟨areaIndex (2,8,9),true,(143981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[41, 23, 40, 238, 58, 229, 16],⟨areaIndex (2,7,8),true,(119573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 4, 230, 31, 5, 51, 239],⟨areaIndex (1,7,8),true,(4987/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[157, 31, 18, 32, 259, 55, 256],⟨areaIndex (0,1,7),true,(7437/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[158, 28, 229, 22, 158],⟨areaIndex (3,5,8),false,(99579/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(99579/200000)⟩, ⟨areaIndex (0,1,7),true,(7437/40000)⟩, ⟨areaIndex (1,7,8),true,(4987/40000)⟩,
   ⟨areaIndex (2,7,8),true,(119573/1000000)⟩, ⟨areaIndex (2,8,9),true,(143981/500000)⟩, ⟨areaIndex (3,4,8),true,(90453/500000)⟩,
   ⟨areaIndex (4,7,9),true,(99581/1000000)⟩, ⟨areaIndex (3,4,7),true,(121391/1000000)⟩, ⟨areaIndex (1,2,8),true,(49669/500000)⟩,
   ⟨areaIndex (0,5,8),false,(406911/1000000)⟩, ⟨areaIndex (2,3,4),false,(659681/1000000)⟩, ⟨areaIndex (0,1,5),false,(118039/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[159, 29, 230, 23, 16, 226, 14],⟨areaIndex (4,8,9),false,(451257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[160, 30, 231, 24, 205, 13],⟨areaIndex (5,8,9),false,(448407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[17, 29, 232, 32, 263, 58, 260],⟨areaIndex (0,1,8),true,(63417/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[207, 21, 7, 233, 250, 212, 16],⟨areaIndex (1,3,8),false,(49701/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[208, 22, 8, 234, 163, 239],⟨areaIndex (2,3,8),false,(24469/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[209, 23, 9, 235, 20, 26],⟨areaIndex (2,4,8),false,(71571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[210, 24, 10, 236, 210],⟨areaIndex (2,8,9),false,(467117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[211, 25, 11, 237, 212, 49],⟨areaIndex (3,8,9),false,(243033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[212, 26, 12, 238, 30, 51],⟨areaIndex (4,5,8),true,(129887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 224, 50, 233, 68, 239, 67],⟨areaIndex (2,5,7),true,(82049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[2, 225, 51, 234, 215, 3],⟨areaIndex (2,7,9),false,(49163/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[3, 226, 52, 235, 40, 29],⟨areaIndex (5,7,8),true,(105407/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(105407/1000000)⟩, ⟨areaIndex (2,7,9),false,(49163/125000)⟩, ⟨areaIndex (2,5,7),true,(82049/250000)⟩,
   ⟨areaIndex (4,5,8),true,(129887/1000000)⟩, ⟨areaIndex (3,8,9),false,(243033/500000)⟩, ⟨areaIndex (2,8,9),false,(467117/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(71571/250000)⟩, ⟨areaIndex (2,3,8),false,(24469/50000)⟩, ⟨areaIndex (1,3,8),false,(49701/100000)⟩,
   ⟨areaIndex (0,1,8),true,(63417/500000)⟩, ⟨areaIndex (5,8,9),false,(448407/1000000)⟩, ⟨areaIndex (4,8,9),false,(451257/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[11, 227, 18, 233, 262, 47],⟨areaIndex (0,7,9),true,(91129/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,0,5, false⟩,[11, 228, 230, 1, 22, 223],⟨areaIndex (0,5,7),false,(599449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,1,2, false⟩,[12, 229, 231, 2, 63, 22, 260],⟨areaIndex (1,2,7),true,(20161/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,9, false⟩,[13, 230, 232, 3, 73, 19],⟨areaIndex (2,7,9),true,(20841/100000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 231],⟨areaIndex (1,5,9),true,(28981/40000)⟩⟩, .regular ⟨.polynomial 72,[241, 5],⟨areaIndex (2,3,5),true,(705257/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[21, 233],⟨areaIndex (2,5,9),true,(719423/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 274, 264],⟨areaIndex (0,1,3),true,(14877/40000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 271, 262],⟨areaIndex (0,1,4),true,(156417/500000)⟩⟩, .regular ⟨.polynomial 47,[275, 272, 26],⟨areaIndex (0,3,4),true,(183453/500000)⟩⟩,
   .regular ⟨.polynomial 49,[267, 24, 246],⟨areaIndex (1,3,8),true,(12427/40000)⟩⟩, .regular ⟨.polynomial 50,[57, 26, 247],⟨areaIndex (2,3,8),true,(15931/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(15931/50000)⟩, ⟨areaIndex (1,3,8),true,(12427/40000)⟩, ⟨areaIndex (0,3,4),true,(183453/500000)⟩,
   ⟨areaIndex (0,1,4),true,(156417/500000)⟩, ⟨areaIndex (0,1,3),true,(14877/40000)⟩, ⟨areaIndex (2,5,9),true,(719423/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(705257/1000000)⟩, ⟨areaIndex (1,5,9),true,(28981/40000)⟩, ⟨areaIndex (2,7,9),true,(20841/100000)⟩,
   ⟨areaIndex (1,2,7),true,(20161/200000)⟩, ⟨areaIndex (0,5,7),false,(599449/1000000)⟩, ⟨areaIndex (0,7,9),true,(91129/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 51,[54, 254, 15],⟨areaIndex (2,4,5),true,(170713/500000)⟩⟩, .regular ⟨.polynomial 53,[229, 9, 242],⟨areaIndex (2,5,7),false,(109331/200000)⟩⟩,
   .regular ⟨.polynomial 76,[247, 32, 241],⟨areaIndex (4,8,9),true,(285581/1000000)⟩⟩, .regular ⟨.polynomial 77,[15, 244, 242],⟨areaIndex (5,8,9),true,(291407/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[289, 9, 75, 274, 240],⟨areaIndex (1,2,5),true,(62431/500000)⟩⟩, .regular ⟨.polynomial 8,[287, 10, 278, 0, 236],⟨areaIndex (0,2,5),true,(20061/125000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 2, 279, 260, 234],⟨areaIndex (0,5,8),true,(21/160)⟩⟩, .regular ⟨.polynomial 56,[238, 46, 2, 74, 12],⟨areaIndex (1,4,5),false,(154927/200000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 4, 15, 262, 236],⟨areaIndex (1,5,8),true,(30589/250000)⟩⟩, .regular ⟨.polynomial 11,[8, 45, 14, 260, 192],⟨areaIndex (4,5,9),true,(68339/500000)⟩⟩,
   .regular ⟨.polynomial 11,[193, 48, 15, 261, 9],⟨areaIndex (3,5,9),false,(278037/500000)⟩⟩, .regular ⟨.polynomial 78,[10, 7, 265, 1, 239],⟨areaIndex (4,5,8),true,(132307/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(132307/1000000)⟩, ⟨areaIndex (3,5,9),false,(278037/500000)⟩, ⟨areaIndex (4,5,9),true,(68339/500000)⟩,
   ⟨areaIndex (1,5,8),true,(30589/250000)⟩, ⟨areaIndex (1,4,5),false,(154927/200000)⟩, ⟨areaIndex (0,5,8),true,(21/160)⟩,
   ⟨areaIndex (0,2,5),true,(20061/125000)⟩, ⟨areaIndex (1,2,5),true,(62431/500000)⟩, ⟨areaIndex (5,8,9),true,(291407/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(285581/1000000)⟩, ⟨areaIndex (2,5,7),false,(109331/200000)⟩, ⟨areaIndex (2,4,5),true,(170713/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 57,[70, 251, 20, 260, 239],⟨areaIndex (3,7,9),true,(117819/1000000)⟩⟩, .regular ⟨.polynomial 79,[66, 252, 261, 9, 29],⟨areaIndex (5,7,8),true,(106069/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[69, 19, 287, 284, 245],⟨areaIndex (0,2,9),true,(24641/125000)⟩⟩, .regular ⟨.polynomial 58,[289, 256, 26, 5, 249],⟨areaIndex (4,7,9),true,(50817/500000)⟩⟩,
   .regular ⟨.polynomial 74,[290, 255, 75, 0, 39],⟨areaIndex (0,7,9),true,(183067/1000000)⟩⟩, .regular ⟨.polynomial 60,[289, 22, 256, 11, 0, 271, 15],⟨areaIndex (0,8,9),true,(180839/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[19, 23, 61, 13, 55, 272, 201],⟨areaIndex (1,8,9),true,(303579/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 6, 24, 288, 289, 76, 250],⟨areaIndex (2,3,7),true,(13439/125000)⟩⟩,
   .regular ⟨.polynomial 22,[274, 7, 16, 0, 25, 268, 37],⟨areaIndex (3,5,7),true,(233759/1000000)⟩⟩, .regular ⟨.polynomial 63,[306, 18, 291, 296, 6, 287, 39],⟨areaIndex (0,1,9),true,(9351/50000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 19, 27, 288, 292, 10, 253],⟨areaIndex (2,4,8),true,(120051/1000000)⟩⟩, .regular ⟨.polynomial 26,[29, 262, 277, 10, 23, 264, 36],⟨areaIndex (3,5,8),true,(269963/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(269963/1000000)⟩, ⟨areaIndex (2,4,8),true,(120051/1000000)⟩, ⟨areaIndex (0,1,9),true,(9351/50000)⟩,
   ⟨areaIndex (3,5,7),true,(233759/1000000)⟩, ⟨areaIndex (2,3,7),true,(13439/125000)⟩, ⟨areaIndex (1,8,9),true,(303579/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(180839/1000000)⟩, ⟨areaIndex (0,7,9),true,(183067/1000000)⟩, ⟨areaIndex (4,7,9),true,(50817/500000)⟩,
   ⟨areaIndex (0,2,9),true,(24641/125000)⟩, ⟨areaIndex (5,7,8),true,(106069/1000000)⟩, ⟨areaIndex (3,7,9),true,(117819/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 26,[30, 263, 278, 11, 24, 265, 48],⟨areaIndex (2,7,9),true,(213253/1000000)⟩⟩, .regular ⟨.polynomial 64,[24, 264, 279, 9, 2, 266, 38],⟨areaIndex (4,5,8),true,(4161/31250)⟩⟩,
   .regular ⟨.polynomial 29,[19, 298, 12],⟨areaIndex (0,5,7),true,(330319/1000000)⟩⟩, .regular ⟨.polynomial 29,[37, 299, 13],⟨areaIndex (0,5,8),false,(20019/50000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 55, 276],⟨areaIndex (2,3,8),true,(64017/200000)⟩⟩, .regular ⟨.polynomial 81,[48, 57, 72],⟨areaIndex (2,3,9),true,(99633/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 284, 4],⟨areaIndex (2,4,5),true,(346203/1000000)⟩⟩, .regular ⟨.polynomial 33,[288, 6, 15],⟨areaIndex (2,4,9),true,(407887/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[260, 7, 273],⟨areaIndex (2,5,7),false,(135453/250000)⟩⟩, .regular ⟨.polynomial 67,[281, 20, 272],⟨areaIndex (3,8,9),true,(303819/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 275, 273],⟨areaIndex (5,8,9),true,(292069/1000000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (2,4,9),false,(653797/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(653797/1000000)⟩, ⟨areaIndex (5,8,9),true,(292069/1000000)⟩, ⟨areaIndex (3,8,9),true,(303819/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(135453/250000)⟩, ⟨areaIndex (2,4,9),true,(407887/1000000)⟩, ⟨areaIndex (2,4,5),true,(346203/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(99633/1000000)⟩, ⟨areaIndex (2,3,8),true,(64017/200000)⟩, ⟨areaIndex (0,5,8),false,(20019/50000)⟩,
   ⟨areaIndex (0,5,7),true,(330319/1000000)⟩, ⟨areaIndex (4,5,8),true,(4161/31250)⟩, ⟨areaIndex (2,7,9),true,(213253/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[4],⟨areaIndex (2,4,5),false,(592113/1000000)⟩⟩, .regular ⟨.polynomial 38,[42],⟨areaIndex (4,5,9),false,(280577/1000000)⟩⟩,
   .support 39 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [4, 58] ⟨areaIndex (1,3,9),true,(39053/250000)⟩, .support 40 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [5, 61] ⟨areaIndex (3,5,9),true,(170647/1000000)⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (2,3,4),false,(653797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[51, 27, 313, 34, 326, 36, 50],⟨areaIndex (1,2,8),true,(24913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[276, 283, 25, 15, 44, 293, 292],⟨areaIndex (3,4,7),true,(60971/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[277, 284, 26, 16, 317, 33],⟨areaIndex (4,7,9),true,(318/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[278, 9, 26, 37, 46, 295, 294],⟨areaIndex (3,4,8),true,(91947/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[278, 21, 36, 46, 315, 15, 50],⟨areaIndex (2,8,9),true,(58073/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[38, 20, 37, 312, 55, 303, 60],⟨areaIndex (2,7,8),true,(61289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 4, 304, 27, 5, 48, 313],⟨areaIndex (1,7,8),true,(31301/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(31301/250000)⟩, ⟨areaIndex (2,7,8),true,(61289/500000)⟩, ⟨areaIndex (2,8,9),true,(58073/200000)⟩,
   ⟨areaIndex (3,4,8),true,(91947/500000)⟩, ⟨areaIndex (4,7,9),true,(318/3125)⟩, ⟨areaIndex (3,4,7),true,(60971/500000)⟩,
   ⟨areaIndex (1,2,8),true,(24913/250000)⟩, ⟨areaIndex (2,3,4),false,(653797/1000000)⟩, ⟨areaIndex (3,5,9),true,(170647/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(39053/250000)⟩, ⟨areaIndex (4,5,9),false,(280577/1000000)⟩, ⟨areaIndex (2,4,5),false,(592113/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[231, 27, 62, 28, 333, 52, 330],⟨areaIndex (0,1,7),true,(24241/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[232, 25, 303, 20, 232],⟨areaIndex (3,5,8),false,(98783/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[233, 26, 304, 21, 14, 300, 12],⟨areaIndex (4,8,9),false,(445513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[234, 27, 305, 22, 279, 11],⟨areaIndex (5,8,9),false,(111081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 26, 306, 29, 337, 55, 334],⟨areaIndex (0,1,8),true,(15941/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[281, 18, 7, 307, 324, 286, 14],⟨areaIndex (1,3,8),false,(491419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[282, 19, 8, 308, 237, 24],⟨areaIndex (2,3,8),false,(242123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[283, 20, 9, 309, 18, 23],⟨areaIndex (2,4,8),false,(278531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[284, 21, 10, 310, 284],⟨areaIndex (2,8,9),false,(115749/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[285, 22, 11, 311, 286, 46],⟨areaIndex (3,8,9),false,(118457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[286, 23, 12, 312, 27, 48],⟨areaIndex (4,5,8),true,(67109/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 298, 46, 307, 65, 313, 64],⟨areaIndex (2,5,7),true,(8403/25000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(8403/25000)⟩, ⟨areaIndex (4,5,8),true,(67109/500000)⟩, ⟨areaIndex (3,8,9),false,(118457/250000)⟩,
   ⟨areaIndex (2,8,9),false,(115749/250000)⟩, ⟨areaIndex (2,4,8),false,(278531/1000000)⟩, ⟨areaIndex (2,3,8),false,(242123/500000)⟩,
   ⟨areaIndex (1,3,8),false,(491419/1000000)⟩, ⟨areaIndex (0,1,8),true,(15941/125000)⟩, ⟨areaIndex (5,8,9),false,(111081/250000)⟩,
   ⟨areaIndex (4,8,9),false,(445513/1000000)⟩, ⟨areaIndex (3,5,8),false,(98783/200000)⟩, ⟨areaIndex (0,1,7),true,(24241/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[2, 299, 47, 308, 289, 3],⟨areaIndex (2,7,9),false,(389511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[3, 300, 48, 309, 37, 26],⟨areaIndex (5,7,8),true,(13789/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[11, 301, 18, 307, 336, 44],⟨areaIndex (0,7,9),true,(2909/15625)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,0,5, false⟩,[11, 302, 304, 1, 35, 297],⟨areaIndex (0,5,7),false,(595503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,1,2, false⟩,[12, 303, 305, 2, 59, 22, 334],⟨areaIndex (1,2,7),true,(101061/1000000)⟩⟩, .regular ⟨.polynomial 72,[313, 3],⟨areaIndex (2,3,5),true,(355081/500000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 305],⟨areaIndex (2,5,9),true,(180607/250000)⟩⟩, .regular ⟨.polynomial 45,[18, 346, 336],⟨areaIndex (0,1,3),true,(47491/125000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 343, 334],⟨areaIndex (0,1,4),true,(39191/125000)⟩⟩, .regular ⟨.polynomial 47,[347, 344, 24],⟨areaIndex (0,3,4),true,(184947/500000)⟩⟩,
   .regular ⟨.polynomial 49,[339, 22, 318],⟨areaIndex (1,3,8),true,(77801/250000)⟩⟩, .regular ⟨.polynomial 50,[51, 24, 319],⟨areaIndex (2,3,8),true,(32309/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(32309/100000)⟩, ⟨areaIndex (1,3,8),true,(77801/250000)⟩, ⟨areaIndex (0,3,4),true,(184947/500000)⟩,
   ⟨areaIndex (0,1,4),true,(39191/125000)⟩, ⟨areaIndex (0,1,3),true,(47491/125000)⟩, ⟨areaIndex (2,5,9),true,(180607/250000)⟩,
   ⟨areaIndex (2,3,5),true,(355081/500000)⟩, ⟨areaIndex (1,2,7),true,(101061/1000000)⟩, ⟨areaIndex (0,5,7),false,(595503/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(2909/15625)⟩, ⟨areaIndex (5,7,8),true,(13789/125000)⟩, ⟨areaIndex (2,7,9),false,(389511/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 51,[49, 326, 13],⟨areaIndex (2,4,5),true,(347269/1000000)⟩⟩, .regular ⟨.polynomial 76,[318, 29, 312],⟨areaIndex (4,8,9),true,(3597/12500)⟩⟩,
   .regular ⟨.polynomial 77,[12, 315, 313],⟨areaIndex (5,8,9),true,(37039/125000)⟩⟩, .regular ⟨.polynomial 6,[360, 8, 69, 345, 311],⟨areaIndex (1,2,5),true,(62691/500000)⟩⟩,
   .regular ⟨.polynomial 8,[358, 9, 349, 0, 307],⟨areaIndex (0,2,5),true,(161157/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 2, 350, 331, 305],⟨areaIndex (0,5,8),true,(33103/250000)⟩⟩,
   .regular ⟨.polynomial 56,[309, 41, 2, 68, 11],⟨areaIndex (1,4,5),false,(760513/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 39, 12, 330, 262],⟨areaIndex (4,5,9),true,(139411/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[263, 42, 13, 331, 7],⟨areaIndex (3,5,9),false,(107869/200000)⟩⟩, .regular ⟨.polynomial 78,[8, 6, 335, 1, 309],⟨areaIndex (4,5,8),true,(136623/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[62, 321, 57, 330, 309],⟨areaIndex (3,7,9),true,(60091/500000)⟩⟩, .regular ⟨.polynomial 83,[41, 8, 64, 337, 26],⟨areaIndex (1,5,8),true,(62377/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(62377/500000)⟩, ⟨areaIndex (3,7,9),true,(60091/500000)⟩, ⟨areaIndex (4,5,8),true,(136623/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(107869/200000)⟩, ⟨areaIndex (4,5,9),true,(139411/1000000)⟩, ⟨areaIndex (1,4,5),false,(760513/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(33103/250000)⟩, ⟨areaIndex (0,2,5),true,(161157/1000000)⟩, ⟨areaIndex (1,2,5),true,(62691/500000)⟩,
   ⟨areaIndex (5,8,9),true,(37039/125000)⟩, ⟨areaIndex (4,8,9),true,(3597/12500)⟩, ⟨areaIndex (2,4,5),true,(347269/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 79,[60, 323, 332, 9, 26],⟨areaIndex (5,7,8),true,(13893/125000)⟩⟩, .regular ⟨.polynomial 15,[63, 18, 358, 355, 316],⟨areaIndex (0,2,9),true,(208657/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[360, 327, 23, 6, 320],⟨areaIndex (4,7,9),true,(102821/1000000)⟩⟩, .regular ⟨.polynomial 74,[361, 326, 69, 0, 36],⟨areaIndex (0,7,9),true,(186607/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[360, 21, 327, 11, 0, 342, 55],⟨areaIndex (0,8,9),true,(91847/500000)⟩⟩, .regular ⟨.polynomial 61,[13, 6, 22, 358, 359, 68, 320],⟨areaIndex (2,3,7),true,(21737/200000)⟩⟩,
   .regular ⟨.polynomial 22,[344, 7, 15, 0, 23, 338, 33],⟨areaIndex (3,5,7),true,(29851/125000)⟩⟩, .regular ⟨.polynomial 63,[376, 17, 361, 366, 5, 357, 35],⟨areaIndex (0,1,9),true,(196803/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 18, 25, 358, 362, 10, 323],⟨areaIndex (2,4,8),true,(121203/1000000)⟩⟩, .regular ⟨.polynomial 26,[27, 332, 347, 10, 21, 334, 32],⟨areaIndex (3,5,8),true,(137697/500000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 333, 348, 11, 22, 335, 44],⟨areaIndex (2,7,9),true,(217181/1000000)⟩⟩, .regular ⟨.polynomial 65,[369, 329, 57],⟨areaIndex (0,4,5),false,(233357/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(233357/500000)⟩, ⟨areaIndex (2,7,9),true,(217181/1000000)⟩, ⟨areaIndex (3,5,8),true,(137697/500000)⟩,
   ⟨areaIndex (2,4,8),true,(121203/1000000)⟩, ⟨areaIndex (0,1,9),true,(196803/1000000)⟩, ⟨areaIndex (3,5,7),true,(29851/125000)⟩,
   ⟨areaIndex (2,3,7),true,(21737/200000)⟩, ⟨areaIndex (0,8,9),true,(91847/500000)⟩, ⟨areaIndex (0,7,9),true,(186607/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(102821/1000000)⟩, ⟨areaIndex (0,2,9),true,(208657/1000000)⟩, ⟨areaIndex (5,7,8),true,(13893/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[18, 368, 11],⟨areaIndex (0,5,7),true,(84139/250000)⟩⟩, .regular ⟨.polynomial 29,[33, 369, 12],⟨areaIndex (0,5,8),false,(391359/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 51, 346],⟨areaIndex (2,3,8),true,(324263/1000000)⟩⟩, .regular ⟨.polynomial 81,[44, 53, 65],⟨areaIndex (2,3,9),true,(54969/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 354, 18],⟨areaIndex (2,4,5),true,(175413/500000)⟩⟩, .regular ⟨.polynomial 33,[358, 6, 14],⟨areaIndex (2,4,9),true,(206501/500000)⟩⟩,
   .regular ⟨.polynomial 82,[330, 7, 343],⟨areaIndex (2,5,7),false,(134471/250000)⟩⟩, .regular ⟨.polynomial 67,[351, 20, 342],⟨areaIndex (3,8,9),true,(153091/500000)⟩⟩,
   .regular ⟨.polynomial 68,[349, 17, 343],⟨areaIndex (4,8,9),true,(288821/1000000)⟩⟩, .regular ⟨.polynomial 69,[20, 346, 344],⟨areaIndex (5,8,9),true,(37143/125000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (2,4,9),false,(324587/500000)⟩⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (2,4,5),false,(293499/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(293499/500000)⟩, ⟨areaIndex (2,4,9),false,(324587/500000)⟩, ⟨areaIndex (5,8,9),true,(37143/125000)⟩,
   ⟨areaIndex (4,8,9),true,(288821/1000000)⟩, ⟨areaIndex (3,8,9),true,(153091/500000)⟩, ⟨areaIndex (2,5,7),false,(134471/250000)⟩,
   ⟨areaIndex (2,4,9),true,(206501/500000)⟩, ⟨areaIndex (2,4,5),true,(175413/500000)⟩, ⟨areaIndex (2,3,9),true,(54969/500000)⟩,
   ⟨areaIndex (2,3,8),true,(324263/1000000)⟩, ⟨areaIndex (0,5,8),false,(391359/1000000)⟩, ⟨areaIndex (0,5,7),true,(84139/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 38,[41],⟨areaIndex (4,5,9),false,(69393/250000)⟩⟩, .support 39 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [5, 55] ⟨areaIndex (1,3,9),true,(159101/1000000)⟩,
   .support 40 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [6, 58] ⟨areaIndex (3,5,9),true,(43299/250000)⟩, .regular ⟨.polynomial 42,[10],⟨areaIndex (2,3,4),false,(324587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[48, 27, 384, 34, 397, 36, 47],⟨areaIndex (1,2,8),true,(99849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[347, 354, 25, 16, 43, 364, 363],⟨areaIndex (3,4,7),true,(61129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[348, 355, 26, 17, 388, 34],⟨areaIndex (4,7,9),true,(102889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[349, 9, 26, 37, 45, 366, 365],⟨areaIndex (3,4,8),true,(93241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, true⟩,[350, 10, 27, 38, 20, 7],⟨areaIndex (4,5,8),false,(340851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[350, 23, 33, 46, 387, 17, 50],⟨areaIndex (2,8,9),true,(292959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[39, 36, 34, 384, 53, 375, 58],⟨areaIndex (2,7,8),true,(62089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 5, 376, 29, 6, 48, 385],⟨areaIndex (1,7,8),true,(125549/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(125549/1000000)⟩, ⟨areaIndex (2,7,8),true,(62089/500000)⟩, ⟨areaIndex (2,8,9),true,(292959/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(340851/1000000)⟩, ⟨areaIndex (3,4,8),true,(93241/500000)⟩, ⟨areaIndex (4,7,9),true,(102889/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(61129/500000)⟩, ⟨areaIndex (1,2,8),true,(99849/1000000)⟩, ⟨areaIndex (2,3,4),false,(324587/500000)⟩,
   ⟨areaIndex (3,5,9),true,(43299/250000)⟩, ⟨areaIndex (1,3,9),true,(159101/1000000)⟩, ⟨areaIndex (4,5,9),false,(69393/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[303, 29, 60, 30, 405, 52, 402],⟨areaIndex (0,1,7),true,(199331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[304, 27, 375, 22, 304],⟨areaIndex (3,5,8),false,(489737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[305, 28, 376, 23, 15, 372, 13],⟨areaIndex (4,8,9),false,(440223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[306, 29, 377, 24, 351, 12],⟨areaIndex (5,8,9),false,(110039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 42, 378, 31, 409, 55, 406],⟨areaIndex (0,1,8),true,(63969/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[353, 19, 7, 379, 396, 358, 15],⟨areaIndex (1,3,8),false,(24231/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[354, 20, 8, 380, 309, 26],⟨areaIndex (2,3,8),false,(59711/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[355, 21, 9, 381, 19, 25],⟨areaIndex (2,4,8),false,(54333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[356, 22, 10, 382, 356],⟨areaIndex (2,8,9),false,(457921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[357, 23, 11, 383, 358, 48],⟨areaIndex (3,8,9),false,(18577/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[358, 24, 12, 384, 29, 50],⟨areaIndex (4,5,8),true,(13821/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 370, 48, 379, 65, 385, 64],⟨areaIndex (2,5,7),true,(171313/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(171313/500000)⟩, ⟨areaIndex (4,5,8),true,(13821/100000)⟩, ⟨areaIndex (3,8,9),false,(18577/40000)⟩,
   ⟨areaIndex (2,8,9),false,(457921/1000000)⟩, ⟨areaIndex (2,4,8),false,(54333/200000)⟩, ⟨areaIndex (2,3,8),false,(59711/125000)⟩,
   ⟨areaIndex (1,3,8),false,(24231/50000)⟩, ⟨areaIndex (0,1,8),true,(63969/500000)⟩, ⟨areaIndex (5,8,9),false,(110039/250000)⟩,
   ⟨areaIndex (4,8,9),false,(440223/1000000)⟩, ⟨areaIndex (3,5,8),false,(489737/1000000)⟩, ⟨areaIndex (0,1,7),true,(199331/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[2, 371, 49, 380, 361, 3],⟨areaIndex (2,7,9),false,(96479/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[3, 372, 50, 381, 17, 28],⟨areaIndex (4,7,8),true,(47589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[4, 373, 51, 382, 40, 28],⟨areaIndex (5,7,8),true,(114649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[12, 374, 20, 1, 409, 46],⟨areaIndex (0,7,9),true,(37909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,5, false⟩,[12, 375, 377, 1, 38, 370],⟨areaIndex (0,5,7),false,(590901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,1,2, false⟩,[13, 376, 378, 2, 61, 24, 407],⟨areaIndex (1,2,7),true,(101289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,2,8, false⟩,[14, 377, 379, 3, 392, 9],⟨areaIndex (2,7,8),false,(48953/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,4,5, true⟩,[15, 378, 380, 4, 22, 30],⟨areaIndex (4,5,7),false,(252351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,5,8, true⟩,[16, 379, 381, 5, 16],⟨areaIndex (5,7,8),false,(63539/250000)⟩⟩, .regular ⟨.polynomial 72,[389, 6],⟨areaIndex (2,3,5),true,(714499/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[23, 381],⟨areaIndex (2,5,9),true,(181007/250000)⟩⟩, .regular ⟨.polynomial 45,[22, 422, 412],⟨areaIndex (0,1,3),true,(385331/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(385331/1000000)⟩, ⟨areaIndex (2,5,9),true,(181007/250000)⟩, ⟨areaIndex (2,3,5),true,(714499/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(63539/250000)⟩, ⟨areaIndex (4,5,7),false,(252351/1000000)⟩, ⟨areaIndex (2,7,8),false,(48953/200000)⟩,
   ⟨areaIndex (1,2,7),true,(101289/1000000)⟩, ⟨areaIndex (0,5,7),false,(590901/1000000)⟩, ⟨areaIndex (0,7,9),true,(37909/200000)⟩,
   ⟨areaIndex (5,7,8),true,(114649/1000000)⟩, ⟨areaIndex (4,7,8),true,(47589/500000)⟩, ⟨areaIndex (2,7,9),false,(96479/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 46,[19, 419, 410],⟨areaIndex (0,1,4),true,(156969/500000)⟩⟩, .regular ⟨.polynomial 47,[423, 420, 29],⟨areaIndex (0,3,4),true,(186241/500000)⟩⟩,
   .regular ⟨.polynomial 49,[415, 26, 394],⟨areaIndex (1,3,8),true,(311549/1000000)⟩⟩, .regular ⟨.polynomial 50,[57, 28, 395],⟨areaIndex (2,3,8),true,(325863/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[55, 402, 17],⟨areaIndex (2,4,5),true,(352413/1000000)⟩⟩, .regular ⟨.polynomial 76,[15, 34, 388],⟨areaIndex (4,8,9),true,(291067/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 391, 389],⟨areaIndex (5,8,9),true,(300649/1000000)⟩⟩, .regular ⟨.polynomial 6,[436, 8, 74, 421, 387],⟨areaIndex (1,2,5),true,(15713/125000)⟩⟩,
   .regular ⟨.polynomial 84,[0, 52, 422, 10, 380],⟨areaIndex (1,2,3),true,(11831/125000)⟩⟩, .regular ⟨.polynomial 8,[435, 10, 426, 1, 384],⟨areaIndex (0,2,5),true,(80773/500000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 3, 427, 408, 382],⟨areaIndex (0,5,8),true,(1067/8000)⟩⟩, .regular ⟨.polynomial 11,[6, 44, 12, 406, 338],⟨areaIndex (4,5,9),true,(141533/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(141533/1000000)⟩, ⟨areaIndex (0,5,8),true,(1067/8000)⟩, ⟨areaIndex (0,2,5),true,(80773/500000)⟩,
   ⟨areaIndex (1,2,3),true,(11831/125000)⟩, ⟨areaIndex (1,2,5),true,(15713/125000)⟩, ⟨areaIndex (5,8,9),true,(300649/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(291067/1000000)⟩, ⟨areaIndex (2,4,5),true,(352413/1000000)⟩, ⟨areaIndex (2,3,8),true,(325863/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(311549/1000000)⟩, ⟨areaIndex (0,3,4),true,(186241/500000)⟩, ⟨areaIndex (0,1,4),true,(156969/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 11,[339, 47, 13, 407, 7],⟨areaIndex (3,5,9),false,(130829/250000)⟩⟩, .regular ⟨.polynomial 78,[8, 6, 411, 1, 385],⟨areaIndex (4,5,8),true,(28091/200000)⟩⟩,
   .regular ⟨.polynomial 57,[68, 397, 63, 406, 19],⟨areaIndex (3,7,9),true,(61907/500000)⟩⟩, .regular ⟨.polynomial 85,[11, 8, 413, 55, 30],⟨areaIndex (3,5,8),true,(276129/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[44, 399, 408, 10, 30],⟨areaIndex (4,7,8),true,(23907/250000)⟩⟩, .regular ⟨.polynomial 79,[1, 400, 409, 10, 31],⟨areaIndex (5,7,8),true,(57749/500000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 19, 435, 432, 393],⟨areaIndex (0,2,9),true,(216373/1000000)⟩⟩, .regular ⟨.polynomial 58,[437, 404, 27, 7, 397],⟨areaIndex (4,7,9),true,(25953/250000)⟩⟩,
   .regular ⟨.polynomial 74,[438, 403, 75, 0, 41],⟨areaIndex (0,7,9),true,(18993/100000)⟩⟩, .regular ⟨.polynomial 60,[437, 22, 404, 11, 0, 419, 62],⟨areaIndex (0,8,9),true,(92977/500000)⟩⟩,
   .regular ⟨.polynomial 80,[19, 23, 62, 14, 56, 420, 349],⟨areaIndex (1,8,9),true,(307447/1000000)⟩⟩, .regular ⟨.polynomial 61,[15, 8, 24, 436, 437, 76, 398],⟨areaIndex (2,3,7),true,(109849/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(109849/1000000)⟩, ⟨areaIndex (1,8,9),true,(307447/1000000)⟩, ⟨areaIndex (0,8,9),true,(92977/500000)⟩,
   ⟨areaIndex (0,7,9),true,(18993/100000)⟩, ⟨areaIndex (4,7,9),true,(25953/250000)⟩, ⟨areaIndex (0,2,9),true,(216373/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(57749/500000)⟩, ⟨areaIndex (4,7,8),true,(23907/250000)⟩, ⟨areaIndex (3,5,8),true,(276129/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(61907/500000)⟩, ⟨areaIndex (4,5,8),true,(28091/200000)⟩, ⟨areaIndex (3,5,9),false,(130829/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 22,[422, 9, 17, 0, 25, 416, 39],⟨areaIndex (3,5,7),true,(244311/1000000)⟩⟩, .regular ⟨.polynomial 63,[454, 19, 439, 444, 6, 435, 41],⟨areaIndex (0,1,9),true,(4111/20000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 20, 27, 436, 440, 12, 401],⟨areaIndex (2,4,8),true,(122263/1000000)⟩⟩, .regular ⟨.polynomial 26,[29, 410, 425, 12, 23, 412, 38],⟨areaIndex (3,5,8),true,(280549/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[30, 411, 426, 13, 24, 413, 50],⟨areaIndex (2,7,9),true,(110537/500000)⟩⟩, .regular ⟨.polynomial 29,[18, 445, 11],⟨areaIndex (0,5,7),true,(341873/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[37, 446, 12],⟨areaIndex (0,5,8),false,(382403/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 56, 423],⟨areaIndex (2,3,8),true,(327027/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[49, 58, 72],⟨areaIndex (2,3,9),true,(121453/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 431, 19],⟨areaIndex (2,4,5),true,(177859/500000)⟩⟩,
   .regular ⟨.polynomial 33,[435, 5, 14],⟨areaIndex (2,4,9),true,(208943/500000)⟩⟩, .regular ⟨.polynomial 82,[407, 6, 420],⟨areaIndex (2,5,7),false,(533991/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(533991/1000000)⟩, ⟨areaIndex (2,4,9),true,(208943/500000)⟩, ⟨areaIndex (2,4,5),true,(177859/500000)⟩,
   ⟨areaIndex (2,3,9),true,(121453/1000000)⟩, ⟨areaIndex (2,3,8),true,(327027/1000000)⟩, ⟨areaIndex (0,5,8),false,(382403/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(341873/1000000)⟩, ⟨areaIndex (2,7,9),true,(110537/500000)⟩, ⟨areaIndex (3,5,8),true,(280549/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(122263/1000000)⟩, ⟨areaIndex (0,1,9),true,(4111/20000)⟩, ⟨areaIndex (3,5,7),true,(244311/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 67,[428, 21, 419],⟨areaIndex (3,8,9),true,(154907/500000)⟩⟩, .regular ⟨.polynomial 68,[20, 17, 420],⟨areaIndex (4,8,9),true,(7311/25000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 423, 421],⟨areaIndex (5,8,9),true,(150749/500000)⟩⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (2,4,9),false,(322141/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (2,4,5),false,(291057/500000)⟩⟩, .regular ⟨.polynomial 38,[42],⟨areaIndex (4,5,9),false,(68993/250000)⟩⟩,
   .support 87 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [12, 6] ⟨areaIndex (0,2,5),true,(8171/50000)⟩, .support 39 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [6, 61] ⟨areaIndex (1,3,9),true,(163047/1000000)⟩,
   .support 88 ⟨areaIndex (4,5,8), areaIndex (5,7,8), areaIndex (4,5,7), (1023/1000)⟩ [48, 47] ⟨areaIndex (4,5,8),false,(335771/1000000)⟩, .support 40 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [8, 65] ⟨areaIndex (3,5,9),true,(176513/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[53, 28, 462, 35, 475, 38, 52],⟨areaIndex (1,2,8),true,(50009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[54, 29, 463, 36, 28, 48, 18],⟨areaIndex (2,8,9),true,(74333/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(74333/250000)⟩, ⟨areaIndex (1,2,8),true,(50009/500000)⟩, ⟨areaIndex (3,5,9),true,(176513/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(335771/1000000)⟩, ⟨areaIndex (1,3,9),true,(163047/1000000)⟩, ⟨areaIndex (0,2,5),true,(8171/50000)⟩,
   ⟨areaIndex (4,5,9),false,(68993/250000)⟩, ⟨areaIndex (2,4,5),false,(291057/500000)⟩, ⟨areaIndex (2,4,9),false,(322141/500000)⟩,
   ⟨areaIndex (5,8,9),true,(150749/500000)⟩, ⟨areaIndex (4,8,9),true,(7311/25000)⟩, ⟨areaIndex (3,8,9),true,(154907/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[426, 433, 27, 18, 46, 443, 442],⟨areaIndex (3,4,7),true,(122531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[427, 434, 28, 19, 467, 37],⟨areaIndex (4,7,9),true,(51937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[428, 11, 28, 39, 48, 445, 444],⟨areaIndex (3,4,8),true,(94369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[378, 26, 63, 27, 480, 51, 477],⟨areaIndex (0,1,7),true,(20343/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[379, 24, 450, 20, 379],⟨areaIndex (3,5,8),false,(486973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[380, 25, 451, 21, 13, 447, 11],⟨areaIndex (4,8,9),false,(435887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[381, 26, 452, 22, 426, 8],⟨areaIndex (5,8,9),false,(27327/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 41, 453, 28, 484, 54, 481],⟨areaIndex (0,1,8),true,(128297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[428, 17, 8, 454, 47, 433, 12],⟨areaIndex (1,3,8),false,(11951/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[429, 18, 9, 455, 384, 24],⟨areaIndex (2,3,8),false,(471769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[430, 19, 10, 456, 17, 23],⟨areaIndex (2,4,8),false,(8297/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[431, 20, 11, 457, 431],⟨areaIndex (2,8,9),false,(453567/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(453567/1000000)⟩, ⟨areaIndex (2,4,8),false,(8297/31250)⟩, ⟨areaIndex (2,3,8),false,(471769/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(11951/25000)⟩, ⟨areaIndex (0,1,8),true,(128297/1000000)⟩, ⟨areaIndex (5,8,9),false,(27327/62500)⟩,
   ⟨areaIndex (4,8,9),false,(435887/1000000)⟩, ⟨areaIndex (3,5,8),false,(486973/1000000)⟩, ⟨areaIndex (0,1,7),true,(20343/100000)⟩,
   ⟨areaIndex (3,4,8),true,(94369/500000)⟩, ⟨areaIndex (4,7,9),true,(51937/500000)⟩, ⟨areaIndex (3,4,7),true,(122531/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[432, 21, 12, 458, 433, 47],⟨areaIndex (3,8,9),false,(455621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[433, 22, 13, 459, 27, 49],⟨areaIndex (4,5,8),true,(141983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,8, true⟩,[1, 445, 47, 454, 59, 39],⟨areaIndex (1,7,8),true,(126347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 446, 48, 455, 65, 461, 64],⟨areaIndex (2,5,7),true,(174331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,8, true⟩,[3, 447, 49, 456, 32, 16],⟨areaIndex (2,7,8),true,(63721/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[4, 448, 50, 457, 438, 5],⟨areaIndex (2,7,9),false,(95587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[5, 449, 51, 458, 15, 28],⟨areaIndex (4,7,8),true,(12277/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[6, 450, 52, 459, 39, 28],⟨areaIndex (5,7,8),true,(23761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[14, 451, 18, 1, 486, 46],⟨areaIndex (0,7,9),true,(3006/15625)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,0,5, false⟩,[14, 452, 454, 1, 38, 447],⟨areaIndex (0,5,7),false,(293531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,1,2, false⟩,[15, 453, 455, 2, 62, 23, 484],⟨areaIndex (1,2,7),true,(12681/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,8, false⟩,[16, 454, 456, 3, 469, 11],⟨areaIndex (2,7,8),false,(240837/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(240837/1000000)⟩, ⟨areaIndex (1,2,7),true,(12681/125000)⟩, ⟨areaIndex (0,5,7),false,(293531/500000)⟩,
   ⟨areaIndex (0,7,9),true,(3006/15625)⟩, ⟨areaIndex (5,7,8),true,(23761/200000)⟩, ⟨areaIndex (4,7,8),true,(12277/125000)⟩,
   ⟨areaIndex (2,7,9),false,(95587/250000)⟩, ⟨areaIndex (2,7,8),true,(63721/500000)⟩, ⟨areaIndex (2,5,7),true,(174331/500000)⟩,
   ⟨areaIndex (1,7,8),true,(126347/1000000)⟩, ⟨areaIndex (4,5,8),true,(141983/1000000)⟩, ⟨areaIndex (3,8,9),false,(455621/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(5,8,9), 7,4,5, true⟩,[17, 455, 457, 4, 27, 30],⟨areaIndex (4,5,7),false,(31013/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,5,8, true⟩,[18, 456, 458, 5, 18],⟨areaIndex (5,7,8),false,(7851/31250)⟩⟩,
   .regular ⟨.polynomial 72,[466, 6],⟨areaIndex (2,3,5),true,(143731/200000)⟩⟩, .regular ⟨.polynomial 0,[10, 458],⟨areaIndex (2,5,9),true,(181823/250000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 499, 489],⟨areaIndex (0,1,3),true,(38943/100000)⟩⟩, .regular ⟨.polynomial 46,[21, 496, 487],⟨areaIndex (0,1,4),true,(314297/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[500, 497, 27],⟨areaIndex (0,3,4),true,(187369/500000)⟩⟩, .regular ⟨.polynomial 49,[492, 16, 471],⟨areaIndex (1,3,8),true,(312347/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[56, 481, 31],⟨areaIndex (2,3,4),true,(16269/50000)⟩⟩, .regular ⟨.polynomial 50,[57, 16, 473],⟨areaIndex (2,3,8),true,(330291/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[55, 480, 20],⟨areaIndex (2,4,5),true,(178623/500000)⟩⟩, .regular ⟨.polynomial 76,[16, 33, 466],⟨areaIndex (4,8,9),true,(29509/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(29509/100000)⟩, ⟨areaIndex (2,4,5),true,(178623/500000)⟩, ⟨areaIndex (2,3,8),true,(330291/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(16269/50000)⟩, ⟨areaIndex (1,3,8),true,(312347/1000000)⟩, ⟨areaIndex (0,3,4),true,(187369/500000)⟩,
   ⟨areaIndex (0,1,4),true,(314297/1000000)⟩, ⟨areaIndex (0,1,3),true,(38943/100000)⟩, ⟨areaIndex (2,5,9),true,(181823/250000)⟩,
   ⟨areaIndex (2,3,5),true,(143731/200000)⟩, ⟨areaIndex (5,7,8),false,(7851/31250)⟩, ⟨areaIndex (4,5,7),false,(31013/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 77,[16, 469, 467],⟨areaIndex (5,8,9),true,(60961/200000)⟩⟩, .regular ⟨.polynomial 6,[514, 9, 42, 499, 465],⟨areaIndex (1,2,5),true,(126489/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[43, 1, 503, 484, 458],⟨areaIndex (0,5,8),true,(3371/25000)⟩⟩, .regular ⟨.polynomial 11,[4, 41, 11, 482, 414],⟨areaIndex (4,5,9),true,(144097/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[415, 46, 12, 483, 5],⟨areaIndex (3,5,9),false,(127831/250000)⟩⟩, .regular ⟨.polynomial 78,[6, 4, 487, 1, 461],⟨areaIndex (4,5,8),true,(721/5000)⟩⟩,
   .regular ⟨.polynomial 57,[66, 473, 61, 482, 18],⟨areaIndex (3,7,9),true,(127787/1000000)⟩⟩, .regular ⟨.polynomial 90,[11, 474, 68, 483, 30],⟨areaIndex (1,7,8),true,(12651/100000)⟩⟩,
   .regular ⟨.polynomial 85,[10, 7, 490, 55, 32],⟨areaIndex (3,5,8),true,(142743/500000)⟩⟩, .regular ⟨.polynomial 91,[11, 476, 45, 485, 32],⟨areaIndex (2,7,8),true,(32027/250000)⟩⟩,
   .regular ⟨.polynomial 86,[43, 477, 486, 10, 33],⟨areaIndex (4,7,8),true,(98757/1000000)⟩⟩, .regular ⟨.polynomial 79,[2, 478, 487, 10, 34],⟨areaIndex (5,7,8),true,(15061/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(15061/125000)⟩, ⟨areaIndex (4,7,8),true,(98757/1000000)⟩, ⟨areaIndex (2,7,8),true,(32027/250000)⟩,
   ⟨areaIndex (3,5,8),true,(142743/500000)⟩, ⟨areaIndex (1,7,8),true,(12651/100000)⟩, ⟨areaIndex (3,7,9),true,(127787/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(721/5000)⟩, ⟨areaIndex (3,5,9),false,(127831/250000)⟩, ⟨areaIndex (4,5,9),true,(144097/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3371/25000)⟩, ⟨areaIndex (1,2,5),true,(126489/1000000)⟩, ⟨areaIndex (5,8,9),true,(60961/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 15,[70, 20, 513, 510, 471],⟨areaIndex (0,2,9),true,(223693/1000000)⟩⟩, .regular ⟨.polynomial 58,[515, 482, 28, 9, 475],⟨areaIndex (4,7,9),true,(104829/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[516, 481, 76, 0, 44],⟨areaIndex (0,7,9),true,(192791/1000000)⟩⟩, .regular ⟨.polynomial 60,[515, 23, 482, 56, 0, 497, 63],⟨areaIndex (0,8,9),true,(188703/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[20, 24, 63, 14, 56, 498, 427],⟨areaIndex (1,8,9),true,(19399/62500)⟩⟩, .regular ⟨.polynomial 61,[15, 10, 25, 514, 515, 76, 476],⟨areaIndex (2,3,7),true,(3479/31250)⟩⟩,
   .regular ⟨.polynomial 22,[500, 11, 17, 0, 26, 494, 42],⟨areaIndex (3,5,7),true,(12507/50000)⟩⟩, .regular ⟨.polynomial 63,[532, 19, 517, 522, 6, 513, 44],⟨areaIndex (0,1,9),true,(214293/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 20, 28, 514, 518, 14, 479],⟨areaIndex (2,4,8),true,(24743/200000)⟩⟩, .regular ⟨.polynomial 92,[24, 490, 500, 76, 22, 14, 432],⟨areaIndex (4,7,9),true,(106363/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 489, 504, 15, 24, 491, 40],⟨areaIndex (3,5,8),true,(286221/1000000)⟩⟩, .regular ⟨.polynomial 26,[32, 490, 505, 16, 25, 492, 54],⟨areaIndex (2,7,9),true,(224727/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(224727/1000000)⟩, ⟨areaIndex (3,5,8),true,(286221/1000000)⟩, ⟨areaIndex (4,7,9),true,(106363/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(24743/200000)⟩, ⟨areaIndex (0,1,9),true,(214293/1000000)⟩, ⟨areaIndex (3,5,7),true,(12507/50000)⟩,
   ⟨areaIndex (2,3,7),true,(3479/31250)⟩, ⟨areaIndex (1,8,9),true,(19399/62500)⟩, ⟨areaIndex (0,8,9),true,(188703/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(192791/1000000)⟩, ⟨areaIndex (4,7,9),true,(104829/1000000)⟩, ⟨areaIndex (0,2,9),true,(223693/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 29,[21, 524, 12],⟨areaIndex (0,5,7),true,(43541/125000)⟩⟩, .regular ⟨.polynomial 29,[39, 525, 13],⟨areaIndex (0,5,8),false,(186787/500000)⟩⟩,
   .regular ⟨.polynomial 30,[523, 18, 502],⟨areaIndex (1,3,8),true,(31251/100000)⟩⟩, .regular ⟨.polynomial 31,[9, 17, 503],⟨areaIndex (2,3,8),true,(83109/250000)⟩⟩,
   .regular ⟨.polynomial 81,[54, 64, 75],⟨areaIndex (2,3,9),true,(135377/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 511, 23],⟨areaIndex (2,4,5),true,(72183/200000)⟩⟩,
   .regular ⟨.polynomial 33,[515, 6, 8],⟨areaIndex (2,4,9),true,(42409/100000)⟩⟩, .regular ⟨.polynomial 82,[487, 7, 500],⟨areaIndex (2,5,7),false,(265169/500000)⟩⟩,
   .regular ⟨.polynomial 67,[508, 25, 499],⟨areaIndex (3,8,9),true,(313787/1000000)⟩⟩, .regular ⟨.polynomial 68,[22, 11, 500],⟨areaIndex (4,8,9),true,(7453/25000)⟩⟩,
   .regular ⟨.polynomial 69,[22, 503, 501],⟨areaIndex (5,8,9),true,(38311/125000)⟩⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (2,4,9),false,(127817/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(127817/200000)⟩, ⟨areaIndex (5,8,9),true,(38311/125000)⟩, ⟨areaIndex (4,8,9),true,(7453/25000)⟩,
   ⟨areaIndex (3,8,9),true,(313787/1000000)⟩, ⟨areaIndex (2,5,7),false,(265169/500000)⟩, ⟨areaIndex (2,4,9),true,(42409/100000)⟩,
   ⟨areaIndex (2,4,5),true,(72183/200000)⟩, ⟨areaIndex (2,3,9),true,(135377/1000000)⟩, ⟨areaIndex (2,3,8),true,(83109/250000)⟩,
   ⟨areaIndex (1,3,8),true,(31251/100000)⟩, ⟨areaIndex (0,5,8),false,(186787/500000)⟩, ⟨areaIndex (0,5,7),true,(43541/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 37,[5],⟨areaIndex (2,4,5),false,(57591/100000)⟩⟩, .regular ⟨.polynomial 38,[45],⟨areaIndex (4,5,9),false,(68177/250000)⟩⟩,
   .support 87 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [13, 6] ⟨areaIndex (0,2,5),true,(167749/1000000)⟩, .support 39 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [6, 66] ⟨areaIndex (1,3,9),true,(41789/250000)⟩,
   .support 88 ⟨areaIndex (4,5,8), areaIndex (5,7,8), areaIndex (4,5,7), (1023/1000)⟩ [51, 50] ⟨areaIndex (4,5,8),false,(328869/1000000)⟩, .support 40 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [8, 70] ⟨areaIndex (3,5,9),true,(179673/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[56, 30, 542, 39, 555, 40, 55],⟨areaIndex (1,2,8),true,(20049/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[57, 31, 543, 40, 30, 51, 19],⟨areaIndex (2,8,9),true,(75927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[506, 513, 29, 19, 49, 523, 522],⟨areaIndex (3,4,7),true,(122769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[507, 10, 29, 42, 50, 524, 523],⟨areaIndex (3,4,8),true,(47777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[457, 27, 66, 28, 559, 53, 556],⟨areaIndex (0,1,7),true,(206951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[458, 24, 529, 19, 458],⟨areaIndex (3,5,8),false,(120391/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(120391/250000)⟩, ⟨areaIndex (0,1,7),true,(206951/1000000)⟩, ⟨areaIndex (3,4,8),true,(47777/250000)⟩,
   ⟨areaIndex (3,4,7),true,(122769/1000000)⟩, ⟨areaIndex (2,8,9),true,(75927/250000)⟩, ⟨areaIndex (1,2,8),true,(20049/200000)⟩,
   ⟨areaIndex (3,5,9),true,(179673/1000000)⟩, ⟨areaIndex (4,5,8),false,(328869/1000000)⟩, ⟨areaIndex (1,3,9),true,(41789/250000)⟩,
   ⟨areaIndex (0,2,5),true,(167749/1000000)⟩, ⟨areaIndex (4,5,9),false,(68177/250000)⟩, ⟨areaIndex (2,4,5),false,(57591/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[459, 25, 530, 20, 12, 526, 10],⟨areaIndex (4,8,9),false,(85947/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[460, 26, 531, 21, 505, 7],⟨areaIndex (5,8,9),false,(8637/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 44, 532, 29, 563, 56, 560],⟨areaIndex (0,1,8),true,(25747/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[507, 16, 7, 533, 549, 510],⟨areaIndex (1,8,9),false,(236249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[508, 17, 8, 534, 463, 23],⟨areaIndex (2,3,8),false,(92981/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[509, 18, 9, 535, 509],⟨areaIndex (2,8,9),false,(448577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[510, 19, 10, 536, 511, 49],⟨areaIndex (3,8,9),false,(112277/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[511, 20, 11, 537, 25, 51],⟨areaIndex (4,5,8),true,(29247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,8, true⟩,[1, 523, 49, 532, 29, 39],⟨areaIndex (1,7,8),true,(128987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 524, 50, 533, 66, 539, 65],⟨areaIndex (2,5,7),true,(176953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,8, true⟩,[3, 525, 51, 534, 30, 14],⟨areaIndex (2,7,8),true,(13173/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[4, 526, 52, 535, 13, 25],⟨areaIndex (4,7,8),true,(101307/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(101307/1000000)⟩, ⟨areaIndex (2,7,8),true,(13173/100000)⟩, ⟨areaIndex (2,5,7),true,(176953/500000)⟩,
   ⟨areaIndex (1,7,8),true,(128987/1000000)⟩, ⟨areaIndex (4,5,8),true,(29247/200000)⟩, ⟨areaIndex (3,8,9),false,(112277/250000)⟩,
   ⟨areaIndex (2,8,9),false,(448577/1000000)⟩, ⟨areaIndex (2,3,8),false,(92981/200000)⟩, ⟨areaIndex (1,8,9),false,(236249/500000)⟩,
   ⟨areaIndex (0,1,8),true,(25747/200000)⟩, ⟨areaIndex (5,8,9),false,(8637/20000)⟩, ⟨areaIndex (4,8,9),false,(85947/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[5, 527, 53, 536, 37, 25],⟨areaIndex (5,7,8),true,(7671/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[12, 528, 39, 1, 563, 45],⟨areaIndex (0,7,9),true,(39379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,3,5, true⟩,[13, 529, 40, 2, 541, 14, 57],⟨areaIndex (3,5,7),false,(14927/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[14, 530, 41, 3, 59, 13],⟨areaIndex (5,7,9),false,(205403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,5, false⟩,[14, 531, 533, 3, 38, 526],⟨areaIndex (0,5,7),false,(145377/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,1,2, false⟩,[15, 532, 534, 4, 63, 22, 563],⟨areaIndex (1,2,7),true,(25443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,2,8, false⟩,[16, 533, 535, 5, 548, 12],⟨areaIndex (2,7,8),false,(47069/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,4,5, true⟩,[17, 534, 536, 6, 26, 29],⟨areaIndex (4,5,7),false,(48417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,5,8, true⟩,[18, 535, 537, 7, 18],⟨areaIndex (5,7,8),false,(4917/20000)⟩⟩, .regular ⟨.polynomial 72,[545, 8],⟨areaIndex (2,3,5),true,(361293/500000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 537],⟨areaIndex (2,5,9),true,(36579/50000)⟩⟩, .regular ⟨.polynomial 45,[24, 578, 568],⟨areaIndex (0,1,3),true,(392951/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(392951/1000000)⟩, ⟨areaIndex (2,5,9),true,(36579/50000)⟩, ⟨areaIndex (2,3,5),true,(361293/500000)⟩,
   ⟨areaIndex (5,7,8),false,(4917/20000)⟩, ⟨areaIndex (4,5,7),false,(48417/200000)⟩, ⟨areaIndex (2,7,8),false,(47069/200000)⟩,
   ⟨areaIndex (1,2,7),true,(25443/250000)⟩, ⟨areaIndex (0,5,7),false,(145377/250000)⟩, ⟨areaIndex (5,7,9),false,(205403/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(14927/40000)⟩, ⟨areaIndex (0,7,9),true,(39379/200000)⟩, ⟨areaIndex (5,7,8),true,(7671/62500)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 46,[21, 575, 566],⟨areaIndex (0,1,4),true,(62947/200000)⟩⟩, .regular ⟨.polynomial 47,[579, 576, 27],⟨areaIndex (0,3,4),true,(94277/250000)⟩⟩,
   .regular ⟨.polynomial 49,[571, 17, 550],⟨areaIndex (1,3,8),true,(314987/1000000)⟩⟩, .regular ⟨.polynomial 89,[57, 560, 30],⟨areaIndex (2,3,4),true,(327097/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[58, 17, 552],⟨areaIndex (2,3,8),true,(168029/500000)⟩⟩, .regular ⟨.polynomial 51,[56, 559, 21],⟨areaIndex (2,4,5),true,(7259/20000)⟩⟩,
   .regular ⟨.polynomial 76,[18, 56, 545],⟨areaIndex (4,8,9),true,(30067/100000)⟩⟩, .regular ⟨.polynomial 77,[18, 548, 546],⟨areaIndex (5,8,9),true,(4824/15625)⟩⟩,
   .regular ⟨.polynomial 6,[593, 9, 41, 578, 544],⟨areaIndex (1,2,5),true,(3991/31250)⟩⟩, .regular ⟨.polynomial 9,[42, 1, 582, 563, 537],⟨areaIndex (0,5,8),true,(137173/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 40, 11, 561, 493],⟨areaIndex (4,5,9),true,(4591/31250)⟩⟩, .regular ⟨.polynomial 11,[494, 45, 12, 562, 5],⟨areaIndex (3,5,9),false,(494033/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(494033/1000000)⟩, ⟨areaIndex (4,5,9),true,(4591/31250)⟩, ⟨areaIndex (0,5,8),true,(137173/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(3991/31250)⟩, ⟨areaIndex (5,8,9),true,(4824/15625)⟩, ⟨areaIndex (4,8,9),true,(30067/100000)⟩,
   ⟨areaIndex (2,4,5),true,(7259/20000)⟩, ⟨areaIndex (2,3,8),true,(168029/500000)⟩, ⟨areaIndex (2,3,4),true,(327097/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(314987/1000000)⟩, ⟨areaIndex (0,3,4),true,(94277/250000)⟩, ⟨areaIndex (0,1,4),true,(62947/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 78,[6, 4, 566, 1, 540],⟨areaIndex (4,5,8),true,(148241/1000000)⟩⟩, .regular ⟨.polynomial 57,[67, 552, 61, 561, 18],⟨areaIndex (3,7,9),true,(132797/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[43, 6, 69, 568, 32],⟨areaIndex (1,5,8),true,(133343/1000000)⟩⟩, .regular ⟨.polynomial 90,[12, 554, 70, 563, 32],⟨areaIndex (1,7,8),true,(259/2000)⟩⟩,
   .regular ⟨.polynomial 85,[11, 8, 570, 55, 34],⟨areaIndex (3,5,8),true,(296349/1000000)⟩⟩, .regular ⟨.polynomial 91,[12, 556, 45, 565, 34],⟨areaIndex (2,7,8),true,(414/3125)⟩⟩,
   .regular ⟨.polynomial 86,[44, 557, 566, 11, 35],⟨areaIndex (4,7,8),true,(20367/200000)⟩⟩, .regular ⟨.polynomial 79,[2, 558, 567, 11, 36],⟨areaIndex (5,7,8),true,(125299/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[72, 21, 593, 590, 551],⟨areaIndex (0,2,9),true,(231299/1000000)⟩⟩, .regular ⟨.polynomial 60,[593, 22, 560, 54, 31, 575, 61],⟨areaIndex (0,8,9),true,(192233/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[19, 23, 61, 13, 54, 576, 505],⟨areaIndex (1,8,9),true,(315389/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 9, 24, 592, 593, 76, 554],⟨areaIndex (2,3,7),true,(14143/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(14143/125000)⟩, ⟨areaIndex (1,8,9),true,(315389/1000000)⟩, ⟨areaIndex (0,8,9),true,(192233/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(231299/1000000)⟩, ⟨areaIndex (5,7,8),true,(125299/1000000)⟩, ⟨areaIndex (4,7,8),true,(20367/200000)⟩,
   ⟨areaIndex (2,7,8),true,(414/3125)⟩, ⟨areaIndex (3,5,8),true,(296349/1000000)⟩, ⟨areaIndex (1,7,8),true,(259/2000)⟩,
   ⟨areaIndex (1,5,8),true,(133343/1000000)⟩, ⟨areaIndex (3,7,9),true,(132797/1000000)⟩, ⟨areaIndex (4,5,8),true,(148241/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 22,[578, 10, 16, 0, 25, 572, 33],⟨areaIndex (2,8,9),true,(15451/50000)⟩⟩, .regular ⟨.polynomial 22,[579, 11, 17, 1, 26, 573, 43],⟨areaIndex (3,5,7),true,(64269/250000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 19, 27, 592, 596, 13, 557],⟨areaIndex (2,4,8),true,(62823/500000)⟩⟩, .regular ⟨.polynomial 92,[23, 568, 578, 75, 21, 13, 510],⟨areaIndex (4,7,9),true,(54861/500000)⟩⟩,
   .regular ⟨.polynomial 26,[30, 567, 582, 14, 23, 569, 52],⟨areaIndex (2,7,9),true,(230091/1000000)⟩⟩, .regular ⟨.polynomial 93,[614, 21, 20, 7, 611, 4, 49],⟨areaIndex (0,2,5),true,(173549/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 602, 10],⟨areaIndex (0,5,7),true,(22217/62500)⟩⟩, .regular ⟨.polynomial 29,[38, 603, 11],⟨areaIndex (0,5,8),false,(363209/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[601, 16, 580],⟨areaIndex (1,3,8),true,(631/2000)⟩⟩, .regular ⟨.polynomial 94,[28, 587, 16],⟨areaIndex (2,3,5),true,(725407/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 16, 582],⟨areaIndex (2,3,8),true,(5291/15625)⟩⟩, .regular ⟨.polynomial 81,[54, 10, 74],⟨areaIndex (2,3,9),true,(78951/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(78951/500000)⟩, ⟨areaIndex (2,3,8),true,(5291/15625)⟩, ⟨areaIndex (2,3,5),true,(725407/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(631/2000)⟩, ⟨areaIndex (0,5,8),false,(363209/1000000)⟩, ⟨areaIndex (0,5,7),true,(22217/62500)⟩,
   ⟨areaIndex (0,2,5),true,(173549/1000000)⟩, ⟨areaIndex (2,7,9),true,(230091/1000000)⟩, ⟨areaIndex (4,7,9),true,(54861/500000)⟩,
   ⟨areaIndex (2,4,8),true,(62823/500000)⟩, ⟨areaIndex (3,5,7),true,(64269/250000)⟩, ⟨areaIndex (2,8,9),true,(15451/50000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 32,[9, 590, 23],⟨areaIndex (2,4,5),true,(366887/1000000)⟩⟩, .regular ⟨.polynomial 33,[594, 8, 9],⟨areaIndex (2,4,9),true,(432813/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[566, 9, 579],⟨areaIndex (2,5,7),false,(262487/500000)⟩⟩, .regular ⟨.polynomial 95,[13, 25, 47],⟨areaIndex (3,5,9),true,(18447/100000)⟩⟩,
   .regular ⟨.polynomial 67,[588, 26, 579],⟨areaIndex (3,8,9),true,(318797/1000000)⟩⟩, .regular ⟨.polynomial 68,[22, 13, 580],⟨areaIndex (4,8,9),true,(304557/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[22, 583, 581],⟨areaIndex (5,8,9),true,(311299/1000000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,4,9),false,(633113/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (2,4,5),false,(567187/1000000)⟩⟩, .regular ⟨.polynomial 38,[46],⟨areaIndex (4,5,9),false,(13421/50000)⟩⟩,
   .support 88 ⟨areaIndex (4,5,8), areaIndex (5,7,8), areaIndex (4,5,7), (1023/1000)⟩ [50, 49] ⟨areaIndex (4,5,8),false,(318669/1000000)⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[54, 27, 619, 37, 632, 38, 53],⟨areaIndex (1,2,8),true,(5031/50000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(5031/50000)⟩, ⟨areaIndex (4,5,8),false,(318669/1000000)⟩, ⟨areaIndex (4,5,9),false,(13421/50000)⟩,
   ⟨areaIndex (2,4,5),false,(567187/1000000)⟩, ⟨areaIndex (2,4,9),false,(633113/1000000)⟩, ⟨areaIndex (5,8,9),true,(311299/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(304557/1000000)⟩, ⟨areaIndex (3,8,9),true,(318797/1000000)⟩, ⟨areaIndex (3,5,9),true,(18447/100000)⟩,
   ⟨areaIndex (2,5,7),false,(262487/500000)⟩, ⟨areaIndex (2,4,9),true,(432813/1000000)⟩, ⟨areaIndex (2,4,5),true,(366887/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[55, 28, 620, 38, 27, 49, 19],⟨areaIndex (2,8,9),true,(310553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[583, 590, 59, 18, 47, 600, 599],⟨areaIndex (3,4,7),true,(6151/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[584, 7, 28, 40, 48, 601, 600],⟨areaIndex (3,4,8),true,(193487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[534, 25, 65, 27, 636, 51, 633],⟨areaIndex (0,1,7),true,(210039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[535, 35, 606, 17, 535],⟨areaIndex (3,5,8),false,(29711/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[536, 36, 607, 18, 9, 603, 7],⟨areaIndex (4,8,9),false,(84501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[537, 37, 608, 19, 582, 14],⟨areaIndex (5,8,9),false,(425573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 42, 609, 28, 640, 54, 637],⟨areaIndex (0,1,8),true,(129357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[584, 13, 7, 610, 626, 587],⟨areaIndex (1,8,9),false,(466543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[585, 14, 8, 611, 540, 21],⟨areaIndex (2,3,8),false,(457289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[586, 15, 9, 612, 586],⟨areaIndex (2,8,9),false,(221883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[587, 16, 10, 613, 588, 47],⟨areaIndex (3,8,9),false,(440009/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(440009/1000000)⟩, ⟨areaIndex (2,8,9),false,(221883/500000)⟩, ⟨areaIndex (2,3,8),false,(457289/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(466543/1000000)⟩, ⟨areaIndex (0,1,8),true,(129357/1000000)⟩, ⟨areaIndex (5,8,9),false,(425573/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(84501/200000)⟩, ⟨areaIndex (3,5,8),false,(29711/62500)⟩, ⟨areaIndex (0,1,7),true,(210039/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(193487/1000000)⟩, ⟨areaIndex (3,4,7),true,(6151/50000)⟩, ⟨areaIndex (2,8,9),true,(310553/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[588, 17, 11, 614, 23, 49],⟨areaIndex (4,5,8),true,(150783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,8, true⟩,[1, 600, 47, 609, 28, 38],⟨areaIndex (1,7,8),true,(4167/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 601, 48, 610, 28, 616, 63],⟨areaIndex (2,5,7),true,(180817/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,8, true⟩,[3, 602, 49, 611, 28, 14],⟨areaIndex (2,7,8),true,(137209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[4, 603, 50, 612, 13, 22],⟨areaIndex (4,7,8),true,(52633/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[5, 604, 51, 613, 48, 22],⟨areaIndex (5,7,8),true,(8027/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[12, 605, 38, 1, 640, 44],⟨areaIndex (0,7,9),true,(101341/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,3,5, true⟩,[13, 606, 39, 2, 618, 14, 55],⟨areaIndex (3,5,7),false,(359973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[14, 607, 40, 3, 57, 13],⟨areaIndex (5,7,9),false,(19353/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,0,5, false⟩,[14, 608, 610, 3, 37, 603],⟨areaIndex (0,5,7),false,(287419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,1,2, false⟩,[15, 609, 611, 4, 61, 22, 640],⟨areaIndex (1,2,7),true,(409/4000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,8, false⟩,[16, 610, 612, 5, 625, 12],⟨areaIndex (2,7,8),false,(57373/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(57373/250000)⟩, ⟨areaIndex (1,2,7),true,(409/4000)⟩, ⟨areaIndex (0,5,7),false,(287419/500000)⟩,
   ⟨areaIndex (5,7,9),false,(19353/100000)⟩, ⟨areaIndex (3,5,7),false,(359973/1000000)⟩, ⟨areaIndex (0,7,9),true,(101341/500000)⟩,
   ⟨areaIndex (5,7,8),true,(8027/62500)⟩, ⟨areaIndex (4,7,8),true,(52633/500000)⟩, ⟨areaIndex (2,7,8),true,(137209/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(180817/500000)⟩, ⟨areaIndex (1,7,8),true,(4167/31250)⟩, ⟨areaIndex (4,5,8),true,(150783/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(5,8,9), 7,4,5, true⟩,[17, 611, 613, 6, 25, 26],⟨areaIndex (4,5,7),false,(233867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,5,8, true⟩,[18, 612, 614, 7, 18],⟨areaIndex (5,7,8),false,(239573/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 613],⟨areaIndex (2,5,9),true,(737059/1000000)⟩⟩, .regular ⟨.polynomial 45,[23, 654, 644],⟨areaIndex (0,1,3),true,(396039/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 651, 642],⟨areaIndex (0,1,4),true,(315357/1000000)⟩⟩, .regular ⟨.polynomial 47,[655, 652, 26],⟨areaIndex (0,3,4),true,(379487/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[63, 16, 12],⟨areaIndex (1,5,7),true,(395119/1000000)⟩⟩, .regular ⟨.polynomial 97,[64, 56, 36],⟨areaIndex (1,5,9),true,(760031/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[56, 637, 30],⟨areaIndex (2,3,4),true,(82291/250000)⟩⟩, .regular ⟨.polynomial 98,[57, 18, 55],⟨areaIndex (2,3,5),true,(365927/500000)⟩⟩,
   .regular ⟨.polynomial 50,[58, 18, 630],⟨areaIndex (2,3,8),true,(343353/1000000)⟩⟩, .regular ⟨.polynomial 51,[56, 637, 22],⟨areaIndex (2,4,5),true,(369429/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(369429/1000000)⟩, ⟨areaIndex (2,3,8),true,(343353/1000000)⟩, ⟨areaIndex (2,3,5),true,(365927/500000)⟩,
   ⟨areaIndex (2,3,4),true,(82291/250000)⟩, ⟨areaIndex (1,5,9),true,(760031/1000000)⟩, ⟨areaIndex (1,5,7),true,(395119/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(379487/1000000)⟩, ⟨areaIndex (0,1,4),true,(315357/1000000)⟩, ⟨areaIndex (0,1,3),true,(396039/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(737059/1000000)⟩, ⟨areaIndex (5,7,8),false,(239573/1000000)⟩, ⟨areaIndex (4,5,7),false,(233867/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 76,[19, 56, 623],⟨areaIndex (4,8,9),true,(76997/250000)⟩⟩, .regular ⟨.polynomial 77,[19, 626, 624],⟨areaIndex (5,8,9),true,(4913/15625)⟩⟩,
   .regular ⟨.polynomial 6,[671, 11, 56, 656, 622],⟨areaIndex (1,2,5),true,(64657/500000)⟩⟩, .regular ⟨.polynomial 73,[39, 49, 657, 60, 28],⟨areaIndex (1,2,4),true,(31117/250000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 48, 13, 639, 571],⟨areaIndex (4,5,9),true,(150711/1000000)⟩⟩, .regular ⟨.polynomial 11,[572, 43, 14, 640, 5],⟨areaIndex (3,5,9),false,(236731/500000)⟩⟩,
   .regular ⟨.polynomial 99,[659, 24, 11, 638, 22],⟨areaIndex (1,7,8),true,(6763/50000)⟩⟩, .regular ⟨.polynomial 57,[67, 630, 62, 639, 19],⟨areaIndex (3,7,9),true,(139093/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[36, 6, 70, 77, 35],⟨areaIndex (0,5,8),true,(142123/1000000)⟩⟩, .regular ⟨.polynomial 101,[45, 8, 659, 44, 36],⟨areaIndex (2,4,8),true,(128329/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[46, 8, 71, 648, 35],⟨areaIndex (1,5,8),true,(13739/100000)⟩⟩, .regular ⟨.polynomial 85,[12, 9, 649, 54, 36],⟨areaIndex (3,5,8),true,(155047/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(155047/500000)⟩, ⟨areaIndex (1,5,8),true,(13739/100000)⟩, ⟨areaIndex (2,4,8),true,(128329/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(142123/1000000)⟩, ⟨areaIndex (3,7,9),true,(139093/1000000)⟩, ⟨areaIndex (1,7,8),true,(6763/50000)⟩,
   ⟨areaIndex (3,5,9),false,(236731/500000)⟩, ⟨areaIndex (4,5,9),true,(150711/1000000)⟩, ⟨areaIndex (1,2,4),true,(31117/250000)⟩,
   ⟨areaIndex (1,2,5),true,(64657/500000)⟩, ⟨areaIndex (5,8,9),true,(4913/15625)⟩, ⟨areaIndex (4,8,9),true,(76997/250000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 91,[13, 635, 47, 644, 36],⟨areaIndex (2,7,8),true,(138209/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 11, 651, 12, 38],⟨areaIndex (4,5,8),true,(9717/62500)⟩⟩,
   .regular ⟨.polynomial 86,[47, 637, 646, 13, 38],⟨areaIndex (4,7,8),true,(105991/1000000)⟩⟩, .regular ⟨.polynomial 79,[3, 638, 647, 13, 39],⟨areaIndex (5,7,8),true,(131999/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[672, 25, 639, 70, 33, 654, 61],⟨areaIndex (0,8,9),true,(197221/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 9, 26, 670, 671, 75, 632],⟨areaIndex (2,3,7),true,(115423/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[7, 10, 16, 671, 22, 650, 34],⟨areaIndex (1,8,9),true,(330677/1000000)⟩⟩, .regular ⟨.polynomial 22,[657, 11, 17, 1, 28, 651, 35],⟨areaIndex (2,8,9),true,(40897/125000)⟩⟩,
   .regular ⟨.polynomial 22,[658, 12, 18, 2, 29, 652, 45],⟨areaIndex (3,5,7),true,(132699/500000)⟩⟩, .regular ⟨.polynomial 103,[17, 19, 671, 30, 57, 16, 636],⟨areaIndex (2,4,8),true,(12839/100000)⟩⟩,
   .regular ⟨.polynomial 92,[25, 647, 657, 77, 22, 14, 589],⟨areaIndex (4,7,9),true,(113997/1000000)⟩⟩, .regular ⟨.polynomial 26,[25, 646, 661, 15, 24, 648, 54],⟨areaIndex (2,7,9),true,(237559/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(237559/1000000)⟩, ⟨areaIndex (4,7,9),true,(113997/1000000)⟩, ⟨areaIndex (2,4,8),true,(12839/100000)⟩,
   ⟨areaIndex (3,5,7),true,(132699/500000)⟩, ⟨areaIndex (2,8,9),true,(40897/125000)⟩, ⟨areaIndex (1,8,9),true,(330677/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(115423/1000000)⟩, ⟨areaIndex (0,8,9),true,(197221/1000000)⟩, ⟨areaIndex (5,7,8),true,(131999/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(105991/1000000)⟩, ⟨areaIndex (4,5,8),true,(9717/62500)⟩, ⟨areaIndex (2,7,8),true,(138209/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 93,[693, 22, 21, 7, 690, 4, 51],⟨areaIndex (0,2,5),true,(182561/1000000)⟩⟩, .regular ⟨.polynomial 65,[683, 643, 63],⟨areaIndex (0,4,5),false,(454557/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[679, 19, 658],⟨areaIndex (1,3,8),true,(16063/50000)⟩⟩, .regular ⟨.polynomial 94,[28, 665, 15],⟨areaIndex (2,3,5),true,(746447/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 15, 660],⟨areaIndex (2,3,8),true,(43329/125000)⟩⟩, .regular ⟨.polynomial 81,[55, 9, 72],⟨areaIndex (2,3,9),true,(47171/250000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 668, 16],⟨areaIndex (2,4,5),true,(188431/500000)⟩⟩, .regular ⟨.polynomial 33,[672, 7, 8],⟨areaIndex (2,4,9),true,(111139/250000)⟩⟩,
   .regular ⟨.polynomial 34,[670, 19, 16],⟨areaIndex (2,5,7),true,(45401/125000)⟩⟩, .regular ⟨.polynomial 104,[668, 12, 44],⟨areaIndex (3,4,7),true,(124531/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[13, 26, 49],⟨areaIndex (3,5,9),true,(210961/1000000)⟩⟩, .regular ⟨.polynomial 67,[667, 27, 658],⟨areaIndex (3,8,9),true,(325093/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(325093/1000000)⟩, ⟨areaIndex (3,5,9),true,(210961/1000000)⟩, ⟨areaIndex (3,4,7),true,(124531/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(45401/125000)⟩, ⟨areaIndex (2,4,9),true,(111139/250000)⟩, ⟨areaIndex (2,4,5),true,(188431/500000)⟩,
   ⟨areaIndex (2,3,9),true,(47171/250000)⟩, ⟨areaIndex (2,3,8),true,(43329/125000)⟩, ⟨areaIndex (2,3,5),true,(746447/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(16063/50000)⟩, ⟨areaIndex (0,4,5),false,(454557/1000000)⟩, ⟨areaIndex (0,2,5),true,(182561/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 68,[21, 13, 659],⟨areaIndex (4,8,9),true,(78247/250000)⟩⟩, .regular ⟨.polynomial 69,[21, 662, 660],⟨areaIndex (5,8,9),true,(317999/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[44],⟨areaIndex (0,1,3),false,(620513/1000000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,9),false,(311569/500000)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(138861/250000)⟩⟩, .regular ⟨.polynomial 38,[50],⟨areaIndex (4,5,9),false,(262941/1000000)⟩⟩,
   .support 88 ⟨areaIndex (4,5,8), areaIndex (5,7,8), areaIndex (4,5,7), (1023/1000)⟩ [53, 52] ⟨areaIndex (4,5,8),false,(38173/125000)⟩, .regular ⟨.polynomial 71,[17],⟨areaIndex (0,1,5),false,(454557/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13],⟨areaIndex (2,3,4),false,(311569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[6, 698, 708, 77, 6],⟨areaIndex (0,1,7),false,(434513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[60, 30, 702, 37, 2, 0],⟨areaIndex (0,1,8),false,(345223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[61, 31, 703, 38, 716, 44, 60],⟨areaIndex (1,2,8),true,(50581/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(50581/500000)⟩, ⟨areaIndex (0,1,8),false,(345223/1000000)⟩, ⟨areaIndex (0,1,7),false,(434513/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(311569/500000)⟩, ⟨areaIndex (0,1,5),false,(454557/1000000)⟩, ⟨areaIndex (4,5,8),false,(38173/125000)⟩,
   ⟨areaIndex (4,5,9),false,(262941/1000000)⟩, ⟨areaIndex (2,4,5),false,(138861/250000)⟩, ⟨areaIndex (2,4,9),false,(311569/500000)⟩,
   ⟨areaIndex (0,1,3),false,(620513/1000000)⟩, ⟨areaIndex (5,8,9),true,(317999/1000000)⟩, ⟨areaIndex (4,8,9),true,(78247/250000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[666, 10, 31, 39, 54, 683, 682],⟨areaIndex (3,4,8),true,(196509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,1,5, false⟩,[664, 11, 30, 38, 664],⟨areaIndex (1,5,8),false,(77039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[617, 29, 17, 32, 719, 58, 716],⟨areaIndex (0,1,7),true,(214351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[618, 39, 689, 22, 618],⟨areaIndex (3,5,8),false,(58421/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[619, 40, 690, 23, 12, 686, 10],⟨areaIndex (4,8,9),false,(412051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[620, 41, 691, 24, 665, 18],⟨areaIndex (5,8,9),false,(415369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 40, 692, 32, 723, 61, 720],⟨areaIndex (0,1,8),true,(13023/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[667, 17, 35, 693, 709, 670],⟨areaIndex (1,8,9),false,(458249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[668, 18, 36, 694, 623, 26],⟨areaIndex (2,3,8),false,(111687/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,5, false⟩,[669, 19, 37, 695, 669],⟨areaIndex (2,5,8),false,(20289/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[670, 20, 38, 696, 670],⟨areaIndex (2,8,9),false,(218533/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[671, 21, 39, 697, 672, 53],⟨areaIndex (3,8,9),false,(432067/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(432067/1000000)⟩, ⟨areaIndex (2,8,9),false,(218533/500000)⟩, ⟨areaIndex (2,5,8),false,(20289/100000)⟩,
   ⟨areaIndex (2,3,8),false,(111687/250000)⟩, ⟨areaIndex (1,8,9),false,(458249/1000000)⟩, ⟨areaIndex (0,1,8),true,(13023/100000)⟩,
   ⟨areaIndex (5,8,9),false,(415369/1000000)⟩, ⟨areaIndex (4,8,9),false,(412051/1000000)⟩, ⟨areaIndex (3,5,8),false,(58421/125000)⟩,
   ⟨areaIndex (0,1,7),true,(214351/1000000)⟩, ⟨areaIndex (1,5,8),false,(77039/250000)⟩, ⟨areaIndex (3,4,8),true,(196509/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[672, 22, 40, 698, 29, 55],⟨areaIndex (4,5,8),true,(157839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,8, true⟩,[1, 684, 53, 693, 34, 42],⟨areaIndex (1,7,8),true,(5613/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 685, 54, 694, 34, 700, 71],⟨areaIndex (2,5,7),true,(9307/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,8, true⟩,[3, 686, 55, 695, 34, 43],⟨areaIndex (2,7,8),true,(145033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[4, 687, 56, 696, 677, 5],⟨areaIndex (2,7,9),false,(36949/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,9, false⟩,[5, 688, 57, 697, 5],⟨areaIndex (3,7,9),false,(246067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[6, 689, 58, 698, 17, 29],⟨areaIndex (4,7,8),true,(54833/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[7, 690, 59, 699, 55, 29],⟨areaIndex (5,7,8),true,(135193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,3,5, true⟩,[15, 691, 45, 1, 703, 16, 62],⟨areaIndex (3,5,7),false,(171963/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,1,2, false⟩,[15, 692, 694, 1, 66, 21, 723],⟨areaIndex (1,2,7),true,(51479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,1,5, false⟩,[16, 693, 695, 2, 20, 685],⟨areaIndex (1,5,7),false,(597363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,5, false⟩,[17, 694, 696, 3, 13, 683],⟨areaIndex (2,5,7),false,(513733/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(513733/1000000)⟩, ⟨areaIndex (1,5,7),false,(597363/1000000)⟩, ⟨areaIndex (1,2,7),true,(51479/500000)⟩,
   ⟨areaIndex (3,5,7),false,(171963/500000)⟩, ⟨areaIndex (5,7,8),true,(135193/1000000)⟩, ⟨areaIndex (4,7,8),true,(54833/500000)⟩,
   ⟨areaIndex (3,7,9),false,(246067/1000000)⟩, ⟨areaIndex (2,7,9),false,(36949/100000)⟩, ⟨areaIndex (2,7,8),true,(145033/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(9307/25000)⟩, ⟨areaIndex (1,7,8),true,(5613/40000)⟩, ⟨areaIndex (4,5,8),true,(157839/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(5,8,9), 7,2,8, false⟩,[18, 695, 697, 4, 710, 13],⟨areaIndex (2,7,8),false,(13783/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,9, false⟩,[19, 696, 698, 5, 82, 53],⟨areaIndex (2,7,9),true,(238279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,4,5, true⟩,[20, 697, 699, 6, 31, 32],⟨areaIndex (4,5,7),false,(55799/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,4,8, true⟩,[21, 698, 700, 7, 14, 22],⟨areaIndex (4,7,8),false,(96099/500000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 699],⟨areaIndex (2,5,9),true,(744883/1000000)⟩⟩, .regular ⟨.polynomial 45,[26, 740, 730],⟨areaIndex (0,1,3),true,(400351/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 737, 728],⟨areaIndex (0,1,4),true,(31623/100000)⟩⟩, .regular ⟨.polynomial 47,[741, 738, 30],⟨areaIndex (0,3,4),true,(382509/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[733, 18, 712],⟨areaIndex (1,3,8),true,(13053/40000)⟩⟩, .regular ⟨.polynomial 97,[70, 62, 43],⟨areaIndex (1,5,9),true,(393033/500000)⟩⟩,
   .regular ⟨.polynomial 89,[64, 723, 48],⟨areaIndex (2,3,4),true,(166477/500000)⟩⟩, .regular ⟨.polynomial 98,[65, 20, 62],⟨areaIndex (2,3,5),true,(753101/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(753101/1000000)⟩, ⟨areaIndex (2,3,4),true,(166477/500000)⟩, ⟨areaIndex (1,5,9),true,(393033/500000)⟩,
   ⟨areaIndex (1,3,8),true,(13053/40000)⟩, ⟨areaIndex (0,3,4),true,(382509/1000000)⟩, ⟨areaIndex (0,1,4),true,(31623/100000)⟩,
   ⟨areaIndex (0,1,3),true,(400351/1000000)⟩, ⟨areaIndex (2,5,9),true,(744883/1000000)⟩, ⟨areaIndex (4,7,8),false,(96099/500000)⟩,
   ⟨areaIndex (4,5,7),false,(55799/250000)⟩, ⟨areaIndex (2,7,9),true,(238279/1000000)⟩, ⟨areaIndex (2,7,8),false,(13783/62500)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 50,[66, 20, 716],⟨areaIndex (2,3,8),true,(22091/62500)⟩⟩, .regular ⟨.polynomial 51,[63, 723, 24],⟨areaIndex (2,4,5),true,(379229/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[727, 12, 63],⟨areaIndex (2,4,9),true,(111319/250000)⟩⟩, .regular ⟨.polynomial 76,[20, 64, 710],⟨areaIndex (4,8,9),true,(316663/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[20, 713, 711],⟨areaIndex (5,8,9),true,(321193/1000000)⟩⟩, .regular ⟨.polynomial 6,[758, 12, 64, 743, 709],⟨areaIndex (1,2,5),true,(26341/200000)⟩⟩,
   .regular ⟨.polynomial 105,[42, 60, 744, 5, 31],⟨areaIndex (1,2,3),true,(118881/1000000)⟩⟩, .regular ⟨.polynomial 73,[43, 4, 745, 69, 32],⟨areaIndex (1,2,4),true,(130381/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[47, 50, 5, 727, 6],⟨areaIndex (3,4,9),false,(16143/50000)⟩⟩, .regular ⟨.polynomial 11,[7, 58, 16, 728, 660],⟨areaIndex (4,5,9),true,(82291/500000)⟩⟩,
   .regular ⟨.polynomial 11,[661, 52, 17, 729, 8],⟨areaIndex (3,5,9),false,(111551/250000)⟩⟩, .regular ⟨.polynomial 57,[77, 718, 21, 727, 22],⟨areaIndex (3,7,9),true,(149161/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(149161/1000000)⟩, ⟨areaIndex (3,5,9),false,(111551/250000)⟩, ⟨areaIndex (4,5,9),true,(82291/500000)⟩,
   ⟨areaIndex (3,4,9),false,(16143/50000)⟩, ⟨areaIndex (1,2,4),true,(130381/1000000)⟩, ⟨areaIndex (1,2,3),true,(118881/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(26341/200000)⟩, ⟨areaIndex (5,8,9),true,(321193/1000000)⟩, ⟨areaIndex (4,8,9),true,(316663/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(111319/250000)⟩, ⟨areaIndex (2,4,5),true,(379229/1000000)⟩, ⟨areaIndex (2,3,8),true,(22091/62500)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 100,[41, 7, 79, 85, 40],⟨areaIndex (0,5,8),true,(150409/1000000)⟩⟩, .regular ⟨.polynomial 107,[756, 720, 753, 9, 21],⟨areaIndex (0,8,9),true,(99113/500000)⟩⟩,
   .regular ⟨.polynomial 101,[50, 10, 748, 78, 42],⟨areaIndex (2,4,8),true,(27261/200000)⟩⟩, .regular ⟨.polynomial 83,[51, 10, 80, 737, 40],⟨areaIndex (1,5,8),true,(2261/15625)⟩⟩,
   .regular ⟨.polynomial 108,[19, 11, 0, 64, 44],⟨areaIndex (3,5,8),true,(165691/500000)⟩⟩, .regular ⟨.polynomial 91,[16, 724, 81, 733, 41],⟨areaIndex (2,7,8),true,(73251/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 13, 740, 14, 43],⟨areaIndex (4,5,8),true,(41887/250000)⟩⟩, .regular ⟨.polynomial 86,[54, 726, 735, 15, 43],⟨areaIndex (4,7,8),true,(110457/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[3, 727, 736, 15, 44],⟨areaIndex (5,7,8),true,(140463/1000000)⟩⟩, .regular ⟨.polynomial 74,[763, 728, 7, 82, 52],⟨areaIndex (0,7,9),true,(52869/250000)⟩⟩,
   .regular ⟨.polynomial 109,[29, 729, 86, 731, 52],⟨areaIndex (2,7,9),true,(240031/1000000)⟩⟩, .regular ⟨.polynomial 110,[764, 757, 765, 7, 65, 60, 51],⟨areaIndex (0,4,5),true,(80953/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(80953/500000)⟩, ⟨areaIndex (2,7,9),true,(240031/1000000)⟩, ⟨areaIndex (0,7,9),true,(52869/250000)⟩,
   ⟨areaIndex (5,7,8),true,(140463/1000000)⟩, ⟨areaIndex (4,7,8),true,(110457/1000000)⟩, ⟨areaIndex (4,5,8),true,(41887/250000)⟩,
   ⟨areaIndex (2,7,8),true,(73251/500000)⟩, ⟨areaIndex (3,5,8),true,(165691/500000)⟩, ⟨areaIndex (1,5,8),true,(2261/15625)⟩,
   ⟨areaIndex (2,4,8),true,(27261/200000)⟩, ⟨areaIndex (0,8,9),true,(99113/500000)⟩, ⟨areaIndex (0,5,8),true,(150409/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 60,[764, 31, 731, 83, 2, 746, 36],⟨areaIndex (0,8,9),true,(6443/31250)⟩⟩, .regular ⟨.polynomial 61,[19, 13, 32, 762, 763, 88, 724],⟨areaIndex (2,3,7),true,(59363/500000)⟩⟩,
   .regular ⟨.polynomial 102,[10, 14, 21, 763, 28, 742, 41],⟨areaIndex (1,8,9),true,(45271/125000)⟩⟩, .regular ⟨.polynomial 22,[749, 15, 22, 1, 34, 743, 42],⟨areaIndex (2,8,9),true,(176317/500000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 744, 753, 31, 42, 63, 55],⟨areaIndex (1,4,7),true,(3509/25000)⟩⟩, .regular ⟨.polynomial 111,[71, 56, 73, 61, 27, 77, 36],⟨areaIndex (3,4,8),false,(383173/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[31, 739, 749, 7, 28, 18, 681],⟨areaIndex (4,7,9),true,(121117/1000000)⟩⟩, .regular ⟨.polynomial 26,[31, 738, 753, 19, 30, 740, 63],⟨areaIndex (2,7,9),true,(249871/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[785, 27, 26, 7, 782, 4, 60],⟨areaIndex (0,2,5),true,(196007/1000000)⟩⟩, .regular ⟨.polynomial 112,[780, 11, 21],⟨areaIndex (0,3,9),true,(453637/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 774, 13],⟨areaIndex (0,5,7),true,(5998/15625)⟩⟩, .regular ⟨.polynomial 113,[6, 48, 44],⟨areaIndex (1,4,5),false,(680199/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(680199/1000000)⟩, ⟨areaIndex (0,5,7),true,(5998/15625)⟩, ⟨areaIndex (0,3,9),true,(453637/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(196007/1000000)⟩, ⟨areaIndex (2,7,9),true,(249871/1000000)⟩, ⟨areaIndex (4,7,9),true,(121117/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(383173/1000000)⟩, ⟨areaIndex (1,4,7),true,(3509/25000)⟩, ⟨areaIndex (2,8,9),true,(176317/500000)⟩,
   ⟨areaIndex (1,8,9),true,(45271/125000)⟩, ⟨areaIndex (2,3,7),true,(59363/500000)⟩, ⟨areaIndex (0,8,9),true,(6443/31250)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 114,[770, 20, 17],⟨areaIndex (1,4,5),true,(101313/250000)⟩⟩, .regular ⟨.polynomial 115,[21, 10, 32],⟨areaIndex (1,5,9),true,(165613/200000)⟩⟩,
   .regular ⟨.polynomial 94,[37, 760, 21],⟨areaIndex (2,3,5),true,(388919/500000)⟩⟩, .regular ⟨.polynomial 81,[66, 11, 87],⟨areaIndex (2,3,9),true,(230979/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 762, 21],⟨areaIndex (2,4,5),true,(396853/1000000)⟩⟩, .regular ⟨.polynomial 33,[766, 9, 10],⟨areaIndex (2,4,9),true,(115997/250000)⟩⟩,
   .regular ⟨.polynomial 35,[764, 14, 37],⟨areaIndex (2,5,9),true,(766827/1000000)⟩⟩, .regular ⟨.polynomial 35,[765, 739, 15],⟨areaIndex (5,8,9),false,(402431/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[79, 92, 75],⟨areaIndex (3,4,9),true,(109551/1000000)⟩⟩, .regular ⟨.polynomial 117,[28, 93, 1],⟨areaIndex (3,5,9),true,(63511/250000)⟩⟩,
   .regular ⟨.polynomial 67,[762, 34, 753],⟨areaIndex (3,8,9),true,(335161/1000000)⟩⟩, .regular ⟨.polynomial 68,[27, 16, 754],⟨areaIndex (4,8,9),true,(162287/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(162287/500000)⟩, ⟨areaIndex (3,8,9),true,(335161/1000000)⟩, ⟨areaIndex (3,5,9),true,(63511/250000)⟩,
   ⟨areaIndex (3,4,9),true,(109551/1000000)⟩, ⟨areaIndex (5,8,9),false,(402431/1000000)⟩, ⟨areaIndex (2,5,9),true,(766827/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(115997/250000)⟩, ⟨areaIndex (2,4,5),true,(396853/1000000)⟩, ⟨areaIndex (2,3,9),true,(230979/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(388919/500000)⟩, ⟨areaIndex (1,5,9),true,(165613/200000)⟩, ⟨areaIndex (1,4,5),true,(101313/250000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 69,[27, 757, 755],⟨areaIndex (5,8,9),true,(326463/1000000)⟩⟩, .regular ⟨.polynomial 36,[55],⟨areaIndex (0,3,4),false,(599649/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[55],⟨areaIndex (1,3,4),false,(68377/100000)⟩⟩, .regular ⟨.polynomial 37,[10],⟨areaIndex (2,4,9),false,(603147/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10],⟨areaIndex (2,4,5),false,(134003/250000)⟩⟩, .regular ⟨.polynomial 38,[43],⟨areaIndex (2,5,9),false,(417709/500000)⟩⟩,
   .regular ⟨.polynomial 38,[11],⟨areaIndex (4,5,9),false,(233173/1000000)⟩⟩, .support 118 ⟨areaIndex (2,3,9), areaIndex (3,7,9), areaIndex (2,7,9), (1023/1000)⟩ [74, 73] ⟨areaIndex (2,3,9),false,(243257/500000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[6, 91, 799, 802, 809, 49, 48],⟨areaIndex (1,2,8),true,(102811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[759, 8, 32, 44, 61, 776, 12],⟨areaIndex (3,4,8),true,(203213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[85, 774, 40, 32, 17, 777, 39],⟨areaIndex (4,5,7),true,(2751/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[5, 10, 31, 781, 26, 800],⟨areaIndex (0,5,8),true,(38463/250000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(38463/250000)⟩, ⟨areaIndex (4,5,7),true,(2751/15625)⟩, ⟨areaIndex (3,4,8),true,(203213/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(102811/1000000)⟩, ⟨areaIndex (2,3,9),false,(243257/500000)⟩, ⟨areaIndex (4,5,9),false,(233173/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(417709/500000)⟩, ⟨areaIndex (2,4,5),false,(134003/250000)⟩, ⟨areaIndex (2,4,9),false,(603147/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(68377/100000)⟩, ⟨areaIndex (0,3,4),false,(599649/1000000)⟩, ⟨areaIndex (5,8,9),true,(326463/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[6, 11, 32, 782, 21, 14],⟨areaIndex (3,5,8),true,(166121/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[7, 12, 33, 783, 5, 50],⟨areaIndex (3,8,9),false,(20767/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[8, 13, 34, 784, 21, 52],⟨areaIndex (4,5,8),true,(86701/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, true⟩,[9, 14, 35, 785, 10, 8],⟨areaIndex (4,5,8),false,(276047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[10, 15, 36, 786, 12, 9],⟨areaIndex (4,8,9),false,(94959/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,5,9, false⟩,[11, 16, 37, 787, 11],⟨areaIndex (5,8,9),false,(48723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[4, 773, 54, 782, 27, 788, 23],⟨areaIndex (2,5,7),true,(198611/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[5, 774, 55, 783, 9, 19],⟨areaIndex (4,7,8),true,(59089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[6, 775, 56, 784, 7, 19],⟨areaIndex (5,7,8),true,(36873/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 776, 38, 1, 61, 12, 807],⟨areaIndex (1,2,7),true,(329/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,3,4, true⟩,[5, 777, 39, 2, 40, 61],⟨areaIndex (3,4,7),false,(270591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,9, false⟩,[5, 778, 780, 2, 28, 43],⟨areaIndex (2,7,9),true,(33387/125000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(33387/125000)⟩, ⟨areaIndex (3,4,7),false,(270591/1000000)⟩, ⟨areaIndex (1,2,7),true,(329/3125)⟩,
   ⟨areaIndex (5,7,8),true,(36873/250000)⟩, ⟨areaIndex (4,7,8),true,(59089/500000)⟩, ⟨areaIndex (2,5,7),true,(198611/500000)⟩,
   ⟨areaIndex (5,8,9),false,(48723/125000)⟩, ⟨areaIndex (4,8,9),false,(94959/250000)⟩, ⟨areaIndex (4,5,8),false,(276047/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(86701/500000)⟩, ⟨areaIndex (3,8,9),false,(20767/50000)⟩, ⟨areaIndex (3,5,8),true,(166121/500000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.barycentric ⟨(5,8,9), 7,4,5, true⟩,[6, 779, 781, 3, 8, 17],⟨areaIndex (4,5,7),false,(193961/1000000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(193961/1000000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(599649/1000000)⟩, ⟨areaIndex (0,3,9),true,(453637/1000000)⟩, ⟨areaIndex (0,4,5),true,(80953/500000)⟩,
   ⟨areaIndex (0,5,7),true,(5998/15625)⟩, ⟨areaIndex (0,5,8),true,(38463/250000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,2,7),true,(329/3125)⟩, ⟨areaIndex (1,2,8),true,(102811/1000000)⟩, ⟨areaIndex (1,3,4),false,(68377/100000)⟩,
   ⟨areaIndex (1,4,5),true,(101313/250000)⟩, ⟨areaIndex (1,4,5),false,(680199/1000000)⟩, ⟨areaIndex (1,5,9),true,(165613/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(230979/1000000)⟩, ⟨areaIndex (2,4,5),false,(134003/250000)⟩,
   ⟨areaIndex (2,4,9),true,(115997/250000)⟩, ⟨areaIndex (2,5,7),true,(198611/500000)⟩, ⟨areaIndex (2,5,9),true,(766827/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(33387/125000)⟩, ⟨areaIndex (2,8,9),true,(176317/500000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),false,(270591/1000000)⟩, ⟨areaIndex (3,4,8),true,(203213/1000000)⟩, ⟨areaIndex (3,4,8),false,(383173/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(109551/1000000)⟩, ⟨areaIndex (3,5,9),true,(63511/250000)⟩, ⟨areaIndex (3,7,9),true,(149161/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(335161/1000000)⟩, ⟨areaIndex (4,5,7),true,(2751/15625)⟩, ⟨areaIndex (4,5,7),false,(193961/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(86701/500000)⟩, ⟨areaIndex (4,5,9),false,(233173/1000000)⟩]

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
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hsub : exported.all (state64.contains) = true := by decide +kernel
  intro e he
  exact hb65 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppppStage0
