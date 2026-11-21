module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((229817/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((56281/200000),(907/1000)), ((120309/1000000),(689413/1000000)), ((21133/200000),(758581/1000000)), ((402099/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(839900298867/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (839900298867/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 1 3 5 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 3 5 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 1 2 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 3 4 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 2 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[(2,8,9),(5,8,9)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (2,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,3,7,8,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 10],⟨areaIndex (3,7,8),false,(214257/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 31, 19],⟨areaIndex (2,5,8),false,(148351/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 20, 13],⟨areaIndex (3,8,9),false,(442107/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 21, 19],⟨areaIndex (5,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[58, 50, 56, 53, 13],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 4,[46, 34, 43, 37, 12],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 5,[36, 23, 35, 24, 9],⟨areaIndex (3,8,9),true,(209523/1000000)⟩⟩, .regular ⟨.polynomial 6,[48, 24, 44, 1, 10],⟨areaIndex (1,5,9),true,(35667/250000)⟩⟩,
   .regular ⟨.polynomial 7,[45, 19, 0, 26, 9],⟨areaIndex (1,5,8),true,(31767/125000)⟩⟩, .regular ⟨.polynomial 8,[41, 20, 3, 27, 10],⟨areaIndex (2,5,8),true,(124943/500000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 21, 28, 25, 11],⟨areaIndex (4,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 10,[32, 21, 4, 25, 10],⟨areaIndex (4,8,9),true,(8207/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(8207/62500)⟩, ⟨areaIndex (4,5,8),true,(111151/1000000)⟩, ⟨areaIndex (2,5,8),true,(124943/500000)⟩,
   ⟨areaIndex (1,5,8),true,(31767/125000)⟩, ⟨areaIndex (1,5,9),true,(35667/250000)⟩, ⟨areaIndex (3,8,9),true,(209523/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (5,8,9),false,(628107/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(442107/1000000)⟩, ⟨areaIndex (2,5,8),false,(148351/250000)⟩, ⟨areaIndex (3,7,8),false,(214257/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[27, 22, 0, 24, 8],⟨areaIndex (4,7,9),true,(61099/500000)⟩⟩, .regular ⟨.polynomial 12,[31, 8, 24, 66, 6, 64, 14],⟨areaIndex (0,1,8),true,(5251/40000)⟩⟩,
   .regular ⟨.polynomial 13,[32, 39, 25, 45, 31, 40, 11],⟨areaIndex (2,5,7),true,(224239/1000000)⟩⟩, .regular ⟨.polynomial 14,[57, 34, 43, 52, 55, 38, 18],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 26, 33, 30, 36, 29, 16],⟨areaIndex (3,7,8),true,(609/6250)⟩⟩, .regular ⟨.polynomial 16,[49, 27, 35, 42, 47, 29, 15],⟨areaIndex (3,7,9),true,(83533/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 65, 53],⟨areaIndex (0,1,4),true,(12691/40000)⟩⟩, .regular ⟨.polynomial 18,[55, 3, 41],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩,
   .regular ⟨.polynomial 19,[56, 54, 3],⟨areaIndex (1,3,8),true,(3543/12500)⟩⟩, .regular ⟨.polynomial 20,[52, 47, 4],⟨areaIndex (2,3,8),true,(3543/12500)⟩⟩,
   .regular ⟨.polynomial 21,[49, 12, 11],⟨areaIndex (2,4,5),true,(454037/1000000)⟩⟩, .regular ⟨.polynomial 22,[51, 48, 10],⟨areaIndex (2,4,9),true,(154099/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(154099/500000)⟩, ⟨areaIndex (2,4,5),true,(454037/1000000)⟩, ⟨areaIndex (2,3,8),true,(3543/12500)⟩,
   ⟨areaIndex (1,3,8),true,(3543/12500)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (0,1,4),true,(12691/40000)⟩,
   ⟨areaIndex (3,7,9),true,(83533/500000)⟩, ⟨areaIndex (3,7,8),true,(609/6250)⟩, ⟨areaIndex (1,4,7),true,(10269/100000)⟩,
   ⟨areaIndex (2,5,7),true,(224239/1000000)⟩, ⟨areaIndex (0,1,8),true,(5251/40000)⟩, ⟨areaIndex (4,7,9),true,(61099/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[42, 25, 17],⟨areaIndex (5,8,9),false,(15987/31250)⟩⟩, .regular ⟨.polynomial 24,[73],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (0,1,4),false,(71131/100000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (1,3,4),false,(27309/40000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(345901/500000)⟩⟩, .regular ⟨.polynomial 27,[44],⟨areaIndex (2,5,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[45],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 29,[54],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[49],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .support 30 ⟨areaIndex (2,8,9), areaIndex (5,8,9), areaIndex (2,5,9), (1023/1000)⟩ [57, 8] ⟨areaIndex (2,5,9),true,(139477/1000000)⟩,
   .regular ⟨.polynomial 31,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[12],⟨areaIndex (2,3,4),false,(545963/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(545963/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,9),true,(139477/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(186137/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(345901/500000)⟩, ⟨areaIndex (1,3,4),false,(27309/40000)⟩,
   ⟨areaIndex (0,1,4),false,(71131/100000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (5,8,9),false,(15987/31250)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[9, 71, 83, 22, 31, 44],⟨areaIndex (0,8,9),false,(636571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[10, 72, 84, 23, 87, 78, 8],⟨areaIndex (2,5,8),false,(97317/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 48, 82, 83, 86, 59, 58],⟨areaIndex (3,4,7),true,(120173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 0, 23, 75, 77, 68, 15],⟨areaIndex (2,7,9),true,(61157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[44, 29, 31, 75, 80, 68, 25],⟨areaIndex (2,7,8),true,(26711/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 2, 69, 72, 80, 20, 76],⟨areaIndex (1,7,8),true,(125439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 3, 70, 73, 13, 9],⟨areaIndex (4,5,7),false,(19513/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[8, 61, 33, 21, 45, 13],⟨areaIndex (2,8,9),false,(192393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[9, 62, 34, 22, 73, 61],⟨areaIndex (3,8,9),true,(56603/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, false⟩,[1, 55, 5, 4, 7, 15],⟨areaIndex (2,5,7),false,(159419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 56, 6, 5, 79, 67, 66],⟨areaIndex (3,4,7),true,(68977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[3, 57, 7, 6, 79, 65, 64],⟨areaIndex (3,5,7),true,(405137/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(405137/1000000)⟩, ⟨areaIndex (3,4,7),true,(68977/500000)⟩, ⟨areaIndex (2,5,7),false,(159419/500000)⟩,
   ⟨areaIndex (3,8,9),true,(56603/250000)⟩, ⟨areaIndex (2,8,9),false,(192393/500000)⟩, ⟨areaIndex (4,5,7),false,(19513/40000)⟩,
   ⟨areaIndex (1,7,8),true,(125439/1000000)⟩, ⟨areaIndex (2,7,8),true,(26711/250000)⟩, ⟨areaIndex (2,7,9),true,(61157/500000)⟩,
   ⟨areaIndex (3,4,7),true,(120173/1000000)⟩, ⟨areaIndex (2,5,8),false,(97317/200000)⟩, ⟨areaIndex (0,8,9),false,(636571/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[4, 58, 8, 7, 26, 3],⟨areaIndex (3,7,8),true,(131373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,8, true⟩,[5, 59, 9, 8, 39, 60],⟨areaIndex (5,7,8),true,(27573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[18, 62, 32, 2, 17, 19],⟨areaIndex (3,4,7),false,(32829/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[19, 62, 6, 69, 16, 80],⟨areaIndex (2,3,8),false,(93473/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[20, 63, 7, 70, 84, 18],⟨areaIndex (2,5,8),true,(131233/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[21, 64, 8, 71, 55, 23],⟨areaIndex (2,8,9),false,(1527/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[22, 65, 9, 72, 77, 69],⟨areaIndex (4,5,8),true,(114959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[12, 5, 69, 0, 26, 9],⟨areaIndex (2,5,8),false,(18881/40000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 6],⟨areaIndex (1,3,5),true,(385077/500000)⟩⟩, .regular ⟨.polynomial 34,[16, 7],⟨areaIndex (2,3,5),true,(751559/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 68],⟨areaIndex (3,5,9),true,(731223/1000000)⟩⟩, .regular ⟨.polynomial 35,[86, 6, 4],⟨areaIndex (2,4,5),true,(18817/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(18817/40000)⟩, ⟨areaIndex (3,5,9),true,(731223/1000000)⟩, ⟨areaIndex (2,3,5),true,(751559/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(385077/500000)⟩, ⟨areaIndex (2,5,8),false,(18881/40000)⟩, ⟨areaIndex (4,5,8),true,(114959/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(1527/4000)⟩, ⟨areaIndex (2,5,8),true,(131233/500000)⟩, ⟨areaIndex (2,3,8),false,(93473/200000)⟩,
   ⟨areaIndex (3,4,7),false,(32829/200000)⟩, ⟨areaIndex (5,7,8),true,(27573/200000)⟩, ⟨areaIndex (3,7,8),true,(131373/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[19, 20, 70],⟨areaIndex (2,8,9),true,(161079/500000)⟩⟩, .regular ⟨.polynomial 36,[7, 20, 71],⟨areaIndex (2,7,9),false,(90953/500000)⟩⟩,
   .regular ⟨.polynomial 37,[116, 5, 113, 105, 36],⟨areaIndex (1,2,5),true,(13917/125000)⟩⟩, .regular ⟨.polynomial 4,[0, 92, 101, 5, 33],⟨areaIndex (1,2,3),true,(65563/250000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 92, 95, 4, 18],⟨areaIndex (2,3,4),true,(356433/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 4, 13, 35, 9],⟨areaIndex (2,3,9),true,(209961/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 4, 0, 25, 5],⟨areaIndex (2,3,7),false,(24283/125000)⟩⟩, .regular ⟨.polynomial 41,[3, 20, 103, 2, 0],⟨areaIndex (1,3,4),true,(356869/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 20, 104, 10, 74],⟨areaIndex (2,3,7),true,(177891/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 10, 75, 38, 74],⟨areaIndex (3,4,5),true,(108877/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 22, 1, 0, 19],⟨areaIndex (2,3,5),true,(99773/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(99773/100000)⟩, ⟨areaIndex (3,4,5),true,(108877/1000000)⟩, ⟨areaIndex (2,3,7),true,(177891/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(356869/1000000)⟩, ⟨areaIndex (2,3,7),false,(24283/125000)⟩, ⟨areaIndex (2,3,9),true,(209961/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(356433/1000000)⟩, ⟨areaIndex (1,2,3),true,(65563/250000)⟩, ⟨areaIndex (1,2,5),true,(13917/125000)⟩,
   ⟨areaIndex (2,7,9),false,(90953/500000)⟩, ⟨areaIndex (2,8,9),true,(161079/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 36)
    (index := areaIndex (2,3,5)) (low := (99773/100000))
    (high := (907/1000)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmpmStage0
