module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(682417/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((460309/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((17589/62500),(907/1000)), ((121541/1000000),(344671/500000)), ((21133/200000),(758581/1000000)), ((201059/500000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(53851/62500)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(48034073/50000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(165543469/250000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(135333079037/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (53851/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48034073/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (165543469/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (135333079037/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (0,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,5,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,4,5,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 8 1 2 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 9 2 4 5 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 7 0 1 4 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 4 0 5 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 7 1 2 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 7 1 2 5 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 5 7 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 8 1 2 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 8 0 4 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 0 2 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 1 2 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,4,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,3,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,2,4) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,3,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,4,7) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,8,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (2,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,4,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (5,7,9) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 3 2 4 5 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 4 5 7 8 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 7 8 0 4 5 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (1,4,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (4,5,7,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (5,7,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def terms73 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation74 : Relation := .fan (0,8,9) 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (2,8,9) 7

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨9,0,2,4,8⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨9,0,2,7,8⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 0 2 1 4 7 8

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 0 4 2 7 8 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hbox hs,
   clause43_holds S hbox hs,
   clause44_holds S hbox hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 15],⟨areaIndex (7,8,9),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 15],⟨areaIndex (0,7,8),false,(280287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 46, 42],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[10, 46, 42],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 44, 17],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 5,[5, 31, 28],⟨areaIndex (5,7,9),false,(21113/31250)⟩⟩,
   .regular ⟨.polynomial 6,[59, 48, 57, 55, 15],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 7,[60, 48, 57, 56, 17],⟨areaIndex (0,2,5),true,(27041/250000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 48, 52, 49, 15],⟨areaIndex (0,5,7),true,(114911/500000)⟩⟩, .regular ⟨.polynomial 9,[62, 34, 1, 45, 17],⟨areaIndex (1,2,5),true,(112661/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 35, 51, 0, 12],⟨areaIndex (0,2,5),true,(14857/100000)⟩⟩, .regular ⟨.polynomial 11,[2, 23, 52, 25, 5],⟨areaIndex (0,5,8),true,(63583/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(63583/500000)⟩, ⟨areaIndex (0,2,5),true,(14857/100000)⟩, ⟨areaIndex (1,2,5),true,(112661/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(114911/500000)⟩, ⟨areaIndex (0,2,5),true,(27041/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (5,7,9),false,(21113/31250)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(508137/1000000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩, ⟨areaIndex (7,8,9),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 30, 37, 33, 13],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 13,[60, 26, 53, 32, 8],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 44, 53, 47, 10],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 15,[46, 27, 45, 29, 14],⟨areaIndex (1,5,8),true,(12343/100000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 28, 38, 30, 15],⟨areaIndex (2,5,8),true,(12343/100000)⟩⟩, .regular ⟨.polynomial 17,[10, 42, 58, 53, 19],⟨areaIndex (0,2,9),true,(141333/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 31, 58, 50, 24],⟨areaIndex (1,7,9),true,(105869/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 32, 59, 44, 25],⟨areaIndex (2,7,9),true,(118133/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 33, 60, 7, 26],⟨areaIndex (4,7,9),true,(229899/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 60, 46, 6, 57, 9, 23],⟨areaIndex (0,2,8),true,(23761/200000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 62, 39, 4, 49, 63, 29],⟨areaIndex (2,5,7),true,(73807/500000)⟩⟩, .regular ⟨.polynomial 23,[74, 3, 65, 60, 16, 50, 26],⟨areaIndex (0,2,7),true,(59849/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(59849/500000)⟩, ⟨areaIndex (2,5,7),true,(73807/500000)⟩, ⟨areaIndex (0,2,8),true,(23761/200000)⟩,
   ⟨areaIndex (4,7,9),true,(229899/1000000)⟩, ⟨areaIndex (2,7,9),true,(118133/1000000)⟩, ⟨areaIndex (1,7,9),true,(105869/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(141333/1000000)⟩, ⟨areaIndex (2,5,8),true,(12343/100000)⟩, ⟨areaIndex (1,5,8),true,(12343/100000)⟩,
   ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (4,5,9),true,(93731/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[15, 44, 37, 72, 64, 45, 30],⟨areaIndex (3,4,7),true,(122553/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 11, 50, 59, 61, 44, 27],⟨areaIndex (2,3,7),true,(106169/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 5, 58, 53, 62, 43, 26],⟨areaIndex (1,4,7),true,(67541/500000)⟩⟩, .regular ⟨.polynomial 27,[40, 70, 67, 43, 68, 42, 22],⟨areaIndex (4,8,9),true,(1951/10000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 0, 53, 61, 64, 44, 30],⟨areaIndex (2,4,8),true,(49533/500000)⟩⟩, .regular ⟨.polynomial 29,[73, 41, 69, 45, 71, 43, 26],⟨areaIndex (0,5,8),true,(1951/10000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 41, 71, 54, 12, 44, 30],⟨areaIndex (0,7,8),true,(106199/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 42, 63, 55, 67, 45, 31],⟨areaIndex (1,7,8),true,(48553/500000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 75, 65],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 76, 4],⟨areaIndex (0,2,4),true,(310871/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[77, 3, 49],⟨areaIndex (0,4,7),true,(292199/1000000)⟩⟩, .regular ⟨.polynomial 35,[26, 41, 75],⟨areaIndex (5,7,9),false,(111463/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(111463/200000)⟩, ⟨areaIndex (0,4,7),true,(292199/1000000)⟩, ⟨areaIndex (0,2,4),true,(310871/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (1,7,8),true,(48553/500000)⟩, ⟨areaIndex (0,7,8),true,(106199/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1951/10000)⟩, ⟨areaIndex (2,4,8),true,(49533/500000)⟩, ⟨areaIndex (4,8,9),true,(1951/10000)⟩,
   ⟨areaIndex (1,4,7),true,(67541/500000)⟩, ⟨areaIndex (2,3,7),true,(106169/1000000)⟩, ⟨areaIndex (3,4,7),true,(122553/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[5, 76, 47],⟨areaIndex (0,8,9),true,(292199/1000000)⟩⟩, .regular ⟨.polynomial 37,[71, 10, 12],⟨areaIndex (1,3,4),true,(70127/200000)⟩⟩,
   .regular ⟨.polynomial 38,[71, 22, 54],⟨areaIndex (1,4,5),true,(30943/100000)⟩⟩, .regular ⟨.polynomial 39,[7, 20, 50],⟨areaIndex (1,8,9),true,(11839/40000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 23, 56],⟨areaIndex (2,4,5),true,(39437/125000)⟩⟩, .regular ⟨.polynomial 41,[68, 21, 20],⟨areaIndex (2,4,9),true,(55129/125000)⟩⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (1,3,4),false,(355937/500000)⟩⟩, .regular ⟨.polynomial 43,[2],⟨areaIndex (2,4,9),false,(85563/125000)⟩⟩,
   .regular ⟨.polynomial 43,[2],⟨areaIndex (2,4,5),false,(69871/125000)⟩⟩, .regular ⟨.polynomial 44,[70],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 45 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [63, 10] ⟨areaIndex (4,5,9),true,(25401/200000)⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (2,3,4),false,(85563/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(85563/125000)⟩, ⟨areaIndex (4,5,9),true,(25401/200000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(69871/125000)⟩, ⟨areaIndex (2,4,9),false,(85563/125000)⟩, ⟨areaIndex (1,3,4),false,(355937/500000)⟩,
   ⟨areaIndex (2,4,9),true,(55129/125000)⟩, ⟨areaIndex (2,4,5),true,(39437/125000)⟩, ⟨areaIndex (1,8,9),true,(11839/40000)⟩,
   ⟨areaIndex (1,4,5),true,(30943/100000)⟩, ⟨areaIndex (1,3,4),true,(70127/200000)⟩, ⟨areaIndex (0,8,9),true,(292199/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,5, true⟩,[55, 27, 88, 13, 93, 89],⟨areaIndex (0,5,7),true,(240229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[56, 28, 89, 14, 55, 2],⟨areaIndex (5,7,9),false,(240759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[57, 22, 13, 93, 58, 6],⟨areaIndex (2,8,9),false,(303613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[57, 64, 91, 2, 96, 58],⟨areaIndex (0,4,7),false,(498311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[58, 65, 92, 3, 105, 42, 88],⟨areaIndex (1,2,7),true,(95077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[59, 66, 93, 4, 101, 74, 73],⟨areaIndex (3,4,7),true,(151961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[60, 67, 94, 5, 96, 7],⟨areaIndex (4,7,9),true,(46683/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[61, 67, 18, 25, 108, 45, 91],⟨areaIndex (1,2,8),true,(99527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[13, 2, 29, 90, 91, 17],⟨areaIndex (1,5,7),true,(86057/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[62, 76, 0, 91, 93, 86, 82],⟨areaIndex (2,7,9),true,(149447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[62, 74, 42, 91, 5, 85, 35],⟨areaIndex (2,7,8),true,(4949/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[61, 72, 40, 2, 21, 80, 79],⟨areaIndex (3,4,7),true,(83911/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(83911/500000)⟩, ⟨areaIndex (2,7,8),true,(4949/50000)⟩, ⟨areaIndex (2,7,9),true,(149447/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(86057/500000)⟩, ⟨areaIndex (1,2,8),true,(99527/1000000)⟩, ⟨areaIndex (4,7,9),true,(46683/200000)⟩,
   ⟨areaIndex (3,4,7),true,(151961/1000000)⟩, ⟨areaIndex (1,2,7),true,(95077/1000000)⟩, ⟨areaIndex (0,4,7),false,(498311/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(303613/500000)⟩, ⟨areaIndex (5,7,9),false,(240759/500000)⟩, ⟨areaIndex (0,5,7),true,(240229/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[62, 72, 20, 44, 22, 81, 80],⟨areaIndex (3,4,8),true,(5897/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[13, 1, 88, 35, 114, 113, 28],⟨areaIndex (0,1,7),true,(29707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[18, 7, 4, 89, 52, 23, 94],⟨areaIndex (1,5,7),true,(58651/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[19, 8, 5, 90, 7, 96, 23],⟨areaIndex (1,7,8),true,(61401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,9, true⟩,[20, 9, 6, 91, 100, 67],⟨areaIndex (1,7,9),false,(436131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[21, 10, 7, 92, 24, 90],⟨areaIndex (2,5,7),true,(40793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[22, 11, 8, 93, 21, 20],⟨areaIndex (4,5,7),false,(1258/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[23, 12, 9, 94, 23],⟨areaIndex (4,7,9),false,(442057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[17, 79, 10, 9, 57, 38, 109],⟨areaIndex (0,5,7),true,(7779/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 83, 84, 85, 35, 58, 45],⟨areaIndex (0,2,8),true,(170533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[3, 84, 85, 86, 35, 1],⟨areaIndex (0,7,8),true,(125011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[4, 85, 86, 87, 113, 112, 111],⟨areaIndex (0,8,9),true,(370687/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(370687/1000000)⟩, ⟨areaIndex (0,7,8),true,(125011/1000000)⟩, ⟨areaIndex (0,2,8),true,(170533/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(7779/31250)⟩, ⟨areaIndex (4,7,9),false,(442057/1000000)⟩, ⟨areaIndex (4,5,7),false,(1258/3125)⟩,
   ⟨areaIndex (2,5,7),true,(40793/250000)⟩, ⟨areaIndex (1,7,9),false,(436131/1000000)⟩, ⟨areaIndex (1,7,8),true,(61401/500000)⟩,
   ⟨areaIndex (1,5,7),true,(58651/250000)⟩, ⟨areaIndex (0,1,7),true,(29707/200000)⟩, ⟨areaIndex (3,4,8),true,(5897/50000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[5, 86, 87, 88, 26, 4],⟨areaIndex (4,8,9),false,(308501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[6, 87, 88, 89, 18, 86],⟨areaIndex (7,8,9),true,(59189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,9, true⟩,[24, 0, 86, 88, 76, 9],⟨areaIndex (1,8,9),false,(26953/40000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[25, 1, 87, 89, 9, 100],⟨areaIndex (2,5,8),true,(165553/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[91, 2],⟨areaIndex (0,4,9),true,(179557/250000)⟩⟩, .regular ⟨.polynomial 1,[6, 91],⟨areaIndex (0,5,9),true,(724861/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 92],⟨areaIndex (1,3,5),true,(180663/250000)⟩⟩, .regular ⟨.polynomial 48,[15, 93],⟨areaIndex (1,5,9),true,(180663/250000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 94],⟨areaIndex (2,5,9),true,(69883/100000)⟩⟩, .regular ⟨.polynomial 50,[11, 124, 52],⟨areaIndex (0,2,4),true,(362599/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[128, 125, 21],⟨areaIndex (0,3,4),true,(15197/50000)⟩⟩, .regular ⟨.polynomial 52,[126, 12, 98],⟨areaIndex (0,4,7),true,(311011/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(311011/1000000)⟩, ⟨areaIndex (0,3,4),true,(15197/50000)⟩, ⟨areaIndex (0,2,4),true,(362599/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(69883/100000)⟩, ⟨areaIndex (1,5,9),true,(180663/250000)⟩, ⟨areaIndex (1,3,5),true,(180663/250000)⟩,
   ⟨areaIndex (0,5,9),true,(724861/1000000)⟩, ⟨areaIndex (0,4,9),true,(179557/250000)⟩, ⟨areaIndex (2,5,8),true,(165553/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(26953/40000)⟩, ⟨areaIndex (7,8,9),true,(59189/500000)⟩, ⟨areaIndex (4,8,9),false,(308501/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[20, 65, 10],⟨areaIndex (1,8,9),true,(347049/1000000)⟩⟩, .regular ⟨.polynomial 54,[56, 9, 101],⟨areaIndex (2,4,5),true,(357619/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[113, 28, 31],⟨areaIndex (2,4,9),true,(237931/500000)⟩⟩, .regular ⟨.polynomial 56,[101, 99, 13],⟨areaIndex (5,7,9),true,(152189/500000)⟩⟩,
   .regular ⟨.polynomial 57,[141, 1, 6, 124, 96],⟨areaIndex (1,2,4),true,(58879/500000)⟩⟩, .regular ⟨.polynomial 9,[142, 8, 78, 125, 97],⟨areaIndex (1,2,5),true,(59507/500000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 32, 117, 9, 46],⟨areaIndex (2,5,7),true,(5407/31250)⟩⟩, .regular ⟨.polynomial 59,[93, 46, 1, 44, 10],⟨areaIndex (1,4,5),false,(23337/31250)⟩⟩,
   .regular ⟨.polynomial 60,[29, 104, 12, 106, 42],⟨areaIndex (1,5,8),true,(184883/1000000)⟩⟩, .regular ⟨.polynomial 61,[2, 105, 12, 107, 43],⟨areaIndex (2,5,8),true,(168389/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[32, 6, 134, 31, 89],⟨areaIndex (1,7,9),true,(131911/1000000)⟩⟩, .regular ⟨.polynomial 63,[11, 7, 135, 112, 90],⟨areaIndex (4,7,9),true,(2967/12500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(2967/12500)⟩, ⟨areaIndex (1,7,9),true,(131911/1000000)⟩, ⟨areaIndex (2,5,8),true,(168389/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(184883/1000000)⟩, ⟨areaIndex (1,4,5),false,(23337/31250)⟩, ⟨areaIndex (2,5,7),true,(5407/31250)⟩,
   ⟨areaIndex (1,2,5),true,(59507/500000)⟩, ⟨areaIndex (1,2,4),true,(58879/500000)⟩, ⟨areaIndex (5,7,9),true,(152189/500000)⟩,
   ⟨areaIndex (2,4,9),true,(237931/500000)⟩, ⟨areaIndex (2,4,5),true,(357619/1000000)⟩, ⟨areaIndex (1,8,9),true,(347049/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[111, 8, 0, 110, 29],⟨areaIndex (7,8,9),true,(125153/1000000)⟩⟩, .regular ⟨.polynomial 14,[140, 12, 25, 130, 24],⟨areaIndex (0,1,8),true,(216367/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[141, 112, 68, 113, 96],⟨areaIndex (4,5,8),true,(11949/125000)⟩⟩, .regular ⟨.polynomial 66,[142, 2, 27, 114, 26],⟨areaIndex (0,7,8),true,(74737/500000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 12, 140, 53, 106],⟨areaIndex (4,7,9),true,(65451/250000)⟩⟩, .regular ⟨.polynomial 67,[15, 135, 118, 139, 128, 22, 58],⟨areaIndex (2,5,7),true,(22197/125000)⟩⟩,
   .regular ⟨.polynomial 68,[116, 15, 114, 129, 14, 73, 57],⟨areaIndex (7,8,9),true,(148591/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 2, 23, 130, 139, 120, 103],⟨areaIndex (1,4,7),true,(144277/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 147, 144, 5, 26, 119, 31],⟨areaIndex (0,5,7),true,(21193/62500)⟩⟩, .regular ⟨.polynomial 27,[17, 148, 145, 6, 27, 120, 100],⟨areaIndex (4,8,9),true,(51467/250000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 0, 25, 139, 142, 7, 108],⟨areaIndex (2,4,8),true,(12801/125000)⟩⟩, .regular ⟨.polynomial 29,[23, 119, 147, 8, 30, 121, 39],⟨areaIndex (0,5,8),true,(118321/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(118321/500000)⟩, ⟨areaIndex (2,4,8),true,(12801/125000)⟩, ⟨areaIndex (4,8,9),true,(51467/250000)⟩,
   ⟨areaIndex (0,5,7),true,(21193/62500)⟩, ⟨areaIndex (1,4,7),true,(144277/1000000)⟩, ⟨areaIndex (7,8,9),true,(148591/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(22197/125000)⟩, ⟨areaIndex (4,7,9),true,(65451/250000)⟩, ⟨areaIndex (0,7,8),true,(74737/500000)⟩,
   ⟨areaIndex (4,5,8),true,(11949/125000)⟩, ⟨areaIndex (0,1,8),true,(216367/1000000)⟩, ⟨areaIndex (7,8,9),true,(125153/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 69,[30, 123, 31, 122, 62, 106, 107],⟨areaIndex (0,4,5),true,(8641/50000)⟩⟩, .regular ⟨.polynomial 32,[11, 152, 142],⟨areaIndex (0,1,4),true,(402367/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[153, 10, 125],⟨areaIndex (0,4,7),true,(167737/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 117, 151],⟨areaIndex (5,7,9),false,(448049/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 152, 9],⟨areaIndex (0,8,9),true,(78213/200000)⟩⟩, .regular ⟨.polynomial 38,[146, 20, 14],⟨areaIndex (1,4,5),true,(14939/40000)⟩⟩,
   .regular ⟨.polynomial 70,[147, 39, 41],⟨areaIndex (1,4,9),false,(444663/500000)⟩⟩, .regular ⟨.polynomial 39,[51, 20, 12],⟨areaIndex (1,8,9),true,(50413/125000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 22, 17],⟨areaIndex (2,4,5),true,(366389/1000000)⟩⟩, .regular ⟨.polynomial 41,[144, 59, 16],⟨areaIndex (2,4,9),true,(504251/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[19, 133, 132],⟨areaIndex (4,5,7),true,(35199/125000)⟩⟩, .regular ⟨.polynomial 72,[133, 131, 16],⟨areaIndex (5,7,9),true,(334591/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(334591/1000000)⟩, ⟨areaIndex (4,5,7),true,(35199/125000)⟩, ⟨areaIndex (2,4,9),true,(504251/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(366389/1000000)⟩, ⟨areaIndex (1,8,9),true,(50413/125000)⟩, ⟨areaIndex (1,4,9),false,(444663/500000)⟩,
   ⟨areaIndex (1,4,5),true,(14939/40000)⟩, ⟨areaIndex (0,8,9),true,(78213/200000)⟩, ⟨areaIndex (5,7,9),false,(448049/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(167737/500000)⟩, ⟨areaIndex (0,1,4),true,(402367/1000000)⟩, ⟨areaIndex (0,4,5),true,(8641/50000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[10],⟨areaIndex (1,3,4),false,(597633/1000000)⟩⟩, .regular ⟨.polynomial 43,[4],⟨areaIndex (2,4,9),false,(633611/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4],⟨areaIndex (2,4,5),false,(495749/1000000)⟩⟩, .regular ⟨.polynomial 44,[42],⟨areaIndex (4,5,9),false,(30117/100000)⟩⟩,
   .support 73 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [14, 72] ⟨areaIndex (0,1,7),true,(206371/1000000)⟩, .support 45 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [6, 13] ⟨areaIndex (4,5,9),true,(158261/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[133, 25, 166, 15, 132, 0],⟨areaIndex (5,7,9),false,(434941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,5, false⟩,[133, 7, 167, 22, 133],⟨areaIndex (0,5,7),false,(226273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[134, 8, 168, 23, 181, 38, 164],⟨areaIndex (1,2,7),true,(23937/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[135, 9, 169, 24, 19, 15, 14],⟨areaIndex (1,4,7),false,(52969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[136, 10, 170, 25, 47, 151, 150],⟨areaIndex (3,4,7),true,(17319/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[137, 11, 171, 26, 54, 5],⟨areaIndex (4,7,9),true,(144881/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(144881/500000)⟩, ⟨areaIndex (3,4,7),true,(17319/100000)⟩, ⟨areaIndex (1,4,7),false,(52969/200000)⟩,
   ⟨areaIndex (1,2,7),true,(23937/250000)⟩, ⟨areaIndex (0,5,7),false,(226273/500000)⟩, ⟨areaIndex (5,7,9),false,(434941/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(158261/1000000)⟩, ⟨areaIndex (0,1,7),true,(206371/1000000)⟩, ⟨areaIndex (4,5,9),false,(30117/100000)⟩,
   ⟨areaIndex (2,4,5),false,(495749/1000000)⟩, ⟨areaIndex (2,4,9),false,(633611/1000000)⟩, ⟨areaIndex (1,3,4),false,(597633/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[138, 144, 19, 24, 185, 42, 168],⟨areaIndex (1,2,8),true,(52279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[12, 2, 29, 167, 169, 162, 15],⟨areaIndex (2,7,9),true,(39249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[42, 35, 41, 167, 5, 161, 32],⟨areaIndex (2,7,8),true,(25971/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[13, 3, 1, 162, 2, 168, 19],⟨areaIndex (1,7,8),true,(143831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,9, true⟩,[14, 4, 2, 163, 172, 21],⟨areaIndex (1,7,9),false,(309557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[15, 5, 3, 164, 15],⟨areaIndex (2,7,9),false,(250849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[16, 6, 4, 165, 15, 14],⟨areaIndex (4,5,7),false,(344353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[17, 7, 5, 166, 17],⟨areaIndex (4,7,9),false,(76723/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[1, 154, 155, 41, 29, 35],⟨areaIndex (0,7,8),true,(9109/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 155, 156, 42, 52, 51, 12],⟨areaIndex (1,2,8),true,(4319/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[3, 156, 157, 43, 3],⟨areaIndex (4,5,8),false,(158353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[4, 157, 158, 44, 19, 3],⟨areaIndex (4,8,9),false,(128873/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(128873/500000)⟩, ⟨areaIndex (4,5,8),false,(158353/1000000)⟩, ⟨areaIndex (1,2,8),true,(4319/40000)⟩,
   ⟨areaIndex (0,7,8),true,(9109/50000)⟩, ⟨areaIndex (4,7,9),false,(76723/200000)⟩, ⟨areaIndex (4,5,7),false,(344353/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(250849/1000000)⟩, ⟨areaIndex (1,7,9),false,(309557/1000000)⟩, ⟨areaIndex (1,7,8),true,(143831/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(25971/250000)⟩, ⟨areaIndex (2,7,9),true,(39249/250000)⟩, ⟨areaIndex (1,2,8),true,(52279/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[5, 158, 159, 45, 12, 24],⟨areaIndex (7,8,9),true,(8431/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,7, true⟩,[18, 0, 157, 159, 17, 185],⟨areaIndex (0,7,8),false,(59783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,9, true⟩,[19, 1, 158, 160, 148, 9],⟨areaIndex (1,8,9),false,(308021/500000)⟩⟩, .regular ⟨.polynomial 0,[162, 2],⟨areaIndex (0,4,9),true,(76847/100000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 162],⟨areaIndex (0,5,9),true,(78203/100000)⟩⟩, .regular ⟨.polynomial 52,[192, 8, 164],⟨areaIndex (0,4,7),true,(18409/50000)⟩⟩,
   .regular ⟨.polynomial 74,[9, 190, 5],⟨areaIndex (0,8,9),true,(2219/5000)⟩⟩, .regular ⟨.polynomial 75,[16, 17, 6],⟨areaIndex (2,8,9),true,(859/2000)⟩⟩,
   .regular ⟨.polynomial 56,[166, 164, 7],⟨areaIndex (5,7,9),true,(17731/50000)⟩⟩, .regular ⟨.polynomial 8,[44, 193, 3, 4, 160],⟨areaIndex (0,5,7),true,(1727/5000)⟩⟩,
   .regular ⟨.polynomial 76,[197, 22, 6, 169, 10],⟨areaIndex (0,4,7),true,(381831/1000000)⟩⟩, .regular ⟨.polynomial 77,[30, 182, 0, 26, 25],⟨areaIndex (0,2,7),true,(52627/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(52627/250000)⟩, ⟨areaIndex (0,4,7),true,(381831/1000000)⟩, ⟨areaIndex (0,5,7),true,(1727/5000)⟩,
   ⟨areaIndex (5,7,9),true,(17731/50000)⟩, ⟨areaIndex (2,8,9),true,(859/2000)⟩, ⟨areaIndex (0,8,9),true,(2219/5000)⟩,
   ⟨areaIndex (0,4,7),true,(18409/50000)⟩, ⟨areaIndex (0,5,9),true,(78203/100000)⟩, ⟨areaIndex (0,4,9),true,(76847/100000)⟩,
   ⟨areaIndex (1,8,9),false,(308021/500000)⟩, ⟨areaIndex (0,7,8),false,(59783/250000)⟩, ⟨areaIndex (7,8,9),true,(8431/50000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 78,[31, 170, 2, 20, 10],⟨areaIndex (1,5,7),true,(288007/1000000)⟩⟩, .regular ⟨.polynomial 62,[32, 4, 197, 0, 29],⟨areaIndex (1,7,9),true,(220901/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[2, 172, 4, 23, 12],⟨areaIndex (2,5,7),true,(231917/1000000)⟩⟩, .regular ⟨.polynomial 80,[3, 6, 199, 0, 21],⟨areaIndex (0,5,7),true,(383571/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[5, 174, 0, 175, 21],⟨areaIndex (0,7,8),true,(206713/1000000)⟩⟩, .regular ⟨.polynomial 81,[6, 175, 1, 176, 15],⟨areaIndex (4,5,7),true,(297669/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 9, 202, 0, 34],⟨areaIndex (4,7,9),true,(360379/1000000)⟩⟩, .regular ⟨.polynomial 63,[35, 23, 203, 1, 10],⟨areaIndex (0,4,7),false,(102871/250000)⟩⟩,
   .regular ⟨.polynomial 82,[3, 11, 204, 178, 36],⟨areaIndex (7,8,9),true,(90547/500000)⟩⟩, .regular ⟨.polynomial 83,[36, 2, 7, 192, 27],⟨areaIndex (1,4,7),true,(54863/250000)⟩⟩,
   .regular ⟨.polynomial 84,[37, 1, 8, 31, 28],⟨areaIndex (1,7,8),true,(40151/250000)⟩⟩, .regular ⟨.polynomial 64,[182, 14, 4, 181, 28],⟨areaIndex (7,8,9),true,(1931/10000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(1931/10000)⟩, ⟨areaIndex (1,7,8),true,(40151/250000)⟩, ⟨areaIndex (1,4,7),true,(54863/250000)⟩,
   ⟨areaIndex (7,8,9),true,(90547/500000)⟩, ⟨areaIndex (0,4,7),false,(102871/250000)⟩, ⟨areaIndex (4,7,9),true,(360379/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(297669/1000000)⟩, ⟨areaIndex (0,7,8),true,(206713/1000000)⟩, ⟨areaIndex (0,5,7),true,(383571/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(231917/1000000)⟩, ⟨areaIndex (1,7,9),true,(220901/1000000)⟩, ⟨areaIndex (1,5,7),true,(288007/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 85,[211, 16, 17, 61, 24],⟨areaIndex (0,2,8),true,(331303/1000000)⟩⟩, .regular ⟨.polynomial 86,[0, 1, 18, 34, 23],⟨areaIndex (2,8,9),true,(115081/250000)⟩⟩,
   .regular ⟨.polynomial 65,[24, 27, 213, 184, 185],⟨areaIndex (0,5,8),false,(12567/40000)⟩⟩, .regular ⟨.polynomial 66,[214, 3, 20, 186, 27],⟨areaIndex (0,7,8),true,(114903/500000)⟩⟩,
   .regular ⟨.polynomial 66,[215, 4, 21, 187, 26],⟨areaIndex (4,8,9),true,(123847/500000)⟩⟩, .regular ⟨.polynomial 66,[27, 29, 216, 5, 188],⟨areaIndex (0,8,9),false,(234823/500000)⟩⟩,
   .regular ⟨.polynomial 66,[28, 30, 217, 6, 23],⟨areaIndex (4,7,8),false,(6151/62500)⟩⟩, .regular ⟨.polynomial 87,[3, 187, 24, 189, 4],⟨areaIndex (7,8,9),true,(49849/250000)⟩⟩,
   .regular ⟨.polynomial 88,[34, 3, 209, 6, 29],⟨areaIndex (2,4,8),true,(56453/500000)⟩⟩, .regular ⟨.polynomial 89,[210, 1, 10, 4, 30],⟨areaIndex (4,7,8),true,(23669/250000)⟩⟩,
   .regular ⟨.polynomial 89,[31, 3, 211, 2, 5],⟨areaIndex (1,7,8),false,(84953/500000)⟩⟩, .regular ⟨.polynomial 90,[2, 3, 44, 6, 4],⟨areaIndex (2,8,9),true,(490209/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(490209/1000000)⟩, ⟨areaIndex (1,7,8),false,(84953/500000)⟩, ⟨areaIndex (4,7,8),true,(23669/250000)⟩,
   ⟨areaIndex (2,4,8),true,(56453/500000)⟩, ⟨areaIndex (7,8,9),true,(49849/250000)⟩, ⟨areaIndex (4,7,8),false,(6151/62500)⟩,
   ⟨areaIndex (0,8,9),false,(234823/500000)⟩, ⟨areaIndex (4,8,9),true,(123847/500000)⟩, ⟨areaIndex (0,7,8),true,(114903/500000)⟩,
   ⟨areaIndex (0,5,8),false,(12567/40000)⟩, ⟨areaIndex (2,8,9),true,(115081/250000)⟩, ⟨areaIndex (0,2,8),true,(331303/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 91,[2, 192, 7, 194, 37],⟨areaIndex (7,8,9),true,(12567/62500)⟩⟩, .regular ⟨.polynomial 92,[33, 1, 7, 59, 37],⟨areaIndex (0,2,9),true,(153519/500000)⟩⟩,
   .regular ⟨.polynomial 93,[0, 1, 222, 2, 8],⟨areaIndex (2,7,9),true,(9141/40000)⟩⟩, .regular ⟨.polynomial 94,[35, 2, 223, 10, 9],⟨areaIndex (4,7,9),true,(378057/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[10, 44, 224, 11, 36],⟨areaIndex (7,8,9),false,(204469/1000000)⟩⟩, .regular ⟨.polynomial 95,[63, 0, 47, 41, 1],⟨areaIndex (2,8,9),false,(64213/125000)⟩⟩,
   .regular ⟨.polynomial 96,[20, 17, 8, 239, 219, 30, 7],⟨areaIndex (0,2,4),true,(594959/1000000)⟩⟩, .regular ⟨.polynomial 97,[1, 23, 6, 0, 4, 230, 39],⟨areaIndex (2,7,8),false,(91739/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(91739/1000000)⟩, ⟨areaIndex (0,2,4),true,(594959/1000000)⟩, ⟨areaIndex (2,8,9),false,(64213/125000)⟩,
   ⟨areaIndex (7,8,9),false,(204469/1000000)⟩, ⟨areaIndex (4,7,9),true,(378057/1000000)⟩, ⟨areaIndex (2,7,9),true,(9141/40000)⟩,
   ⟨areaIndex (0,2,9),true,(153519/500000)⟩, ⟨areaIndex (7,8,9),true,(12567/62500)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  exact false_of_endpoints (l := 53) (u := 0)
    (index := areaIndex (2,7,8)) (low := (25971/250000))
    (high := (91739/1000000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmpppStage0
