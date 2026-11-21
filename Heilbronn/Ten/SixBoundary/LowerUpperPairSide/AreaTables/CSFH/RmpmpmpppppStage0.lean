module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((23551/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((72219/250000),(907/1000)), ((119863/1000000),(661359/1000000)), ((21133/200000),(758581/1000000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,9),false,(26065194889/31400000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (26065194889/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (30599867711/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 1 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 0 3 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 9 1 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 4 2 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 7 1 2 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 7 1 2 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,7,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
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

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,1,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (5,7,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 8 2 3 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 1 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 4 0 3 7 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 7 0 1 3 4

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,1,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,1,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,5,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,7,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-1),[(0,4,7),(0,3,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(0,3,7)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (2,4,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 4 5 7 8 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (5,7,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def terms64 : SignedPoly := [((1),[(5,7,9),(4,5,7)]), ((-1023/1000),[(5,7,9)]), ((1023/1000),[(4,7,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation65 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 4 3 5 7 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 5 9 1 2 3 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (3,5,7,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,3,4) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 5 9 1 2 4 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,3,5,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 5 7 0 1 4 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 5 9 1 2 4 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,1,4,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,3,4,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,4,9) 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 8 1 3 4 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 27, 24],⟨areaIndex (5,7,9),false,(144863/200000)⟩⟩, .regular ⟨.polynomial 1,[62, 27, 56, 43, 9],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[32, 26, 31, 28, 3],⟨areaIndex (2,5,7),true,(109009/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 29, 50, 1, 6],⟨areaIndex (0,2,5),true,(48211/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 15, 40, 1, 4],⟨areaIndex (1,5,7),true,(28857/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 15, 41, 17, 4],⟨areaIndex (1,5,8),true,(12991/125000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 25, 32, 29, 8],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 17, 33, 19, 6],⟨areaIndex (2,5,8),true,(1611/15625)⟩⟩,
   .regular ⟨.polynomial 8,[38, 48, 23, 53, 37, 49, 14],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩, .regular ⟨.polynomial 9,[24, 40, 20, 43, 2, 41, 11],⟨areaIndex (4,7,9),true,(14567/125000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 54, 45, 40, 46, 39, 11],⟨areaIndex (1,5,7),true,(140267/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 7, 57, 44, 62, 2, 11],⟨areaIndex (0,3,7),true,(23513/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(23513/250000)⟩, ⟨areaIndex (1,5,7),true,(140267/1000000)⟩, ⟨areaIndex (4,7,9),true,(14567/125000)⟩,
   ⟨areaIndex (2,5,7),true,(130197/1000000)⟩, ⟨areaIndex (2,5,8),true,(1611/15625)⟩, ⟨areaIndex (4,5,9),true,(93731/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(12991/125000)⟩, ⟨areaIndex (1,5,7),true,(28857/250000)⟩, ⟨areaIndex (0,2,5),true,(48211/500000)⟩,
   ⟨areaIndex (2,5,7),true,(109009/1000000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (5,7,9),false,(144863/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 54, 1, 43, 52, 38, 17],⟨areaIndex (2,7,9),true,(104561/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 35, 24, 47, 0, 36, 13],⟨areaIndex (3,4,7),true,(109493/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 31, 40, 54, 56, 35, 17],⟨areaIndex (2,3,7),true,(102919/1000000)⟩⟩, .regular ⟨.polynomial 15,[13, 5, 51, 44, 57, 30, 15],⟨areaIndex (1,4,7),true,(22581/200000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 27, 39, 3, 46, 33, 18],⟨areaIndex (4,7,9),true,(117579/1000000)⟩⟩, .regular ⟨.polynomial 17,[71, 63, 4],⟨areaIndex (0,2,9),true,(290561/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 2, 4],⟨areaIndex (1,3,4),true,(157699/500000)⟩⟩, .regular ⟨.polynomial 19,[56, 13, 33],⟨areaIndex (1,4,5),true,(36241/125000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 49, 6],⟨areaIndex (2,3,4),true,(76353/250000)⟩⟩, .regular ⟨.polynomial 21,[6, 46, 39],⟨areaIndex (2,3,8),true,(288919/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 14, 36],⟨areaIndex (2,4,5),true,(18069/62500)⟩⟩, .regular ⟨.polynomial 23,[52, 10, 6],⟨areaIndex (2,4,9),true,(15757/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(15757/50000)⟩, ⟨areaIndex (2,4,5),true,(18069/62500)⟩, ⟨areaIndex (2,3,8),true,(288919/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(76353/250000)⟩, ⟨areaIndex (1,4,5),true,(36241/125000)⟩, ⟨areaIndex (1,3,4),true,(157699/500000)⟩,
   ⟨areaIndex (0,2,9),true,(290561/1000000)⟩, ⟨areaIndex (4,7,9),true,(117579/1000000)⟩, ⟨areaIndex (1,4,7),true,(22581/200000)⟩,
   ⟨areaIndex (2,3,7),true,(102919/1000000)⟩, ⟨areaIndex (3,4,7),true,(109493/1000000)⟩, ⟨areaIndex (2,7,9),true,(104561/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[15, 24, 11],⟨areaIndex (5,7,9),false,(675557/1000000)⟩⟩, .regular ⟨.polynomial 25,[50, 12, 34],⟨areaIndex (2,8,9),true,(290561/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[79],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[87],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,9),false,(44431/62500)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,5),false,(34243/50000)⟩⟩,
   .regular ⟨.polynomial 29,[23],⟨areaIndex (2,5,9),false,(906269/1000000)⟩⟩, .regular ⟨.polynomial 29,[57],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 30 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [47, 7] ⟨areaIndex (4,5,9),true,(94757/1000000)⟩, .regular ⟨.polynomial 31,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 32,[11],⟨areaIndex (2,3,4),false,(44431/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 75, 23, 93, 17, 77, 66],⟨areaIndex (2,7,9),true,(59241/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(59241/500000)⟩, ⟨areaIndex (2,3,4),false,(44431/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (4,5,9),true,(94757/1000000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,5,9),false,(906269/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(34243/50000)⟩, ⟨areaIndex (2,4,9),false,(44431/62500)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,8,9),true,(290561/1000000)⟩, ⟨areaIndex (5,7,9),false,(675557/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[44, 0, 82, 90, 89, 15, 58],⟨areaIndex (3,4,7),true,(76609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[45, 1, 83, 91, 89, 15, 53],⟨areaIndex (3,7,8),true,(59627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[45, 58, 86, 90, 99, 83, 36],⟨areaIndex (1,2,8),true,(23579/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[46, 59, 87, 91, 85, 56, 50],⟨areaIndex (7,8,9),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[12, 3, 24, 80, 81, 20],⟨areaIndex (1,5,7),true,(73037/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[46, 62, 0, 81, 83, 72, 67],⟨areaIndex (2,7,9),true,(149447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[46, 56, 36, 79, 85, 71, 33],⟨areaIndex (2,7,8),true,(24231/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[46, 54, 78, 2, 24, 66, 65],⟨areaIndex (3,4,7),true,(156671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 0, 73, 29, 5, 83, 81],⟨areaIndex (1,7,8),true,(58811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[16, 28, 3, 74, 106, 105, 102],⟨areaIndex (0,1,7),true,(78217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[17, 29, 4, 75, 102, 28],⟨areaIndex (0,2,7),true,(96663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[18, 30, 5, 76, 45, 27, 83],⟨areaIndex (1,5,7),true,(110617/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(110617/500000)⟩, ⟨areaIndex (0,2,7),true,(96663/1000000)⟩, ⟨areaIndex (0,1,7),true,(78217/500000)⟩,
   ⟨areaIndex (1,7,8),true,(58811/500000)⟩, ⟨areaIndex (3,4,7),true,(156671/1000000)⟩, ⟨areaIndex (2,7,8),true,(24231/250000)⟩,
   ⟨areaIndex (2,7,9),true,(149447/1000000)⟩, ⟨areaIndex (1,5,7),true,(73037/500000)⟩, ⟨areaIndex (7,8,9),true,(112653/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(23579/250000)⟩, ⟨areaIndex (3,7,8),true,(59627/500000)⟩, ⟨areaIndex (3,4,7),true,(76609/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[19, 31, 6, 77, 25, 74],⟨areaIndex (2,5,7),true,(75783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[20, 32, 7, 78, 19, 17],⟨areaIndex (4,5,7),false,(122831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[21, 33, 8, 79, 19, 17],⟨areaIndex (5,7,9),false,(72159/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[20, 62, 9, 2, 30, 74, 73],⟨areaIndex (3,4,7),true,(19799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[21, 62, 26, 44, 31, 75, 74],⟨areaIndex (3,4,8),true,(114797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 65, 66, 67, 113, 112, 7],⟨areaIndex (0,1,8),true,(140213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 66, 67, 68, 110, 50, 7],⟨areaIndex (0,2,8),true,(65513/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[4, 15, 65, 67, 53, 98, 97],⟨areaIndex (1,2,8),true,(95431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 16, 66, 68, 7, 82],⟨areaIndex (2,5,8),true,(68111/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 69],⟨areaIndex (1,3,5),true,(22421/31250)⟩⟩,
   .regular ⟨.polynomial 34,[13, 70],⟨areaIndex (1,5,9),true,(22421/31250)⟩⟩, .regular ⟨.polynomial 35,[16, 71],⟨areaIndex (2,5,9),true,(348387/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(348387/500000)⟩, ⟨areaIndex (1,5,9),true,(22421/31250)⟩, ⟨areaIndex (1,3,5),true,(22421/31250)⟩,
   ⟨areaIndex (2,5,8),true,(68111/500000)⟩, ⟨areaIndex (1,2,8),true,(95431/1000000)⟩, ⟨areaIndex (0,2,8),true,(65513/500000)⟩,
   ⟨areaIndex (0,1,8),true,(140213/1000000)⟩, ⟨areaIndex (3,4,8),true,(114797/1000000)⟩, ⟨areaIndex (3,4,7),true,(19799/125000)⟩,
   ⟨areaIndex (5,7,9),false,(72159/125000)⟩, ⟨areaIndex (4,5,7),false,(122831/250000)⟩, ⟨areaIndex (2,5,7),true,(75783/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[14, 48, 100],⟨areaIndex (0,1,3),true,(171743/500000)⟩⟩, .regular ⟨.polynomial 37,[7, 110, 98],⟨areaIndex (0,1,4),true,(326213/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 111, 90],⟨areaIndex (0,2,4),true,(158513/500000)⟩⟩, .regular ⟨.polynomial 39,[115, 112, 10],⟨areaIndex (0,3,4),true,(300797/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[49, 93, 12],⟨areaIndex (2,3,4),true,(354311/1000000)⟩⟩, .regular ⟨.polynomial 41,[93, 8, 79],⟨areaIndex (2,4,5),true,(161111/500000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 24, 26],⟨areaIndex (2,8,9),true,(22439/62500)⟩⟩, .regular ⟨.polynomial 43,[87, 29, 79],⟨areaIndex (3,5,7),true,(152627/500000)⟩⟩,
   .regular ⟨.polynomial 44,[80, 78, 28],⟨areaIndex (5,7,9),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 1,[130, 9, 65, 111, 77],⟨areaIndex (1,2,5),true,(26573/250000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 28, 99, 10, 41],⟨areaIndex (2,5,7),true,(158891/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 93, 109, 94, 43],⟨areaIndex (3,5,9),true,(5227/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(5227/50000)⟩, ⟨areaIndex (2,5,7),true,(158891/1000000)⟩, ⟨areaIndex (1,2,5),true,(26573/250000)⟩,
   ⟨areaIndex (5,7,9),true,(298653/1000000)⟩, ⟨areaIndex (3,5,7),true,(152627/500000)⟩, ⟨areaIndex (2,8,9),true,(22439/62500)⟩,
   ⟨areaIndex (2,4,5),true,(161111/500000)⟩, ⟨areaIndex (2,3,4),true,(354311/1000000)⟩, ⟨areaIndex (0,3,4),true,(300797/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(158513/500000)⟩, ⟨areaIndex (0,1,4),true,(326213/1000000)⟩, ⟨areaIndex (0,1,3),true,(171743/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[131, 12, 119, 2, 75],⟨areaIndex (0,2,5),true,(3877/40000)⟩⟩, .regular ⟨.polynomial 5,[25, 83, 14, 85, 22],⟨areaIndex (1,5,8),true,(151227/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 2, 14, 97, 40],⟨areaIndex (4,5,9),true,(108583/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 85, 15, 87, 24],⟨areaIndex (2,5,8),true,(137849/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[107, 1, 16, 98, 47],⟨areaIndex (3,5,9),true,(105357/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 22, 17, 129, 108, 125, 43],⟨areaIndex (0,8,9),true,(481/5000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 118, 93, 123, 107, 20, 50],⟨areaIndex (2,5,7),true,(34019/200000)⟩⟩, .regular ⟨.polynomial 48,[2, 122, 19, 119, 110, 31, 45],⟨areaIndex (1,7,9),true,(104931/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[97, 17, 126, 15, 131, 109, 51],⟨areaIndex (0,3,7),true,(99991/1000000)⟩⟩, .regular ⟨.polynomial 50,[20, 110, 17, 124, 19, 66, 53],⟨areaIndex (0,2,7),true,(129669/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 99, 22, 122, 124, 14, 85],⟨areaIndex (2,3,7),true,(13221/125000)⟩⟩, .regular ⟨.polynomial 16,[18, 14, 106, 41, 17, 100, 49],⟨areaIndex (4,7,9),true,(41257/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(41257/250000)⟩, ⟨areaIndex (2,3,7),true,(13221/125000)⟩, ⟨areaIndex (0,2,7),true,(129669/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(99991/1000000)⟩, ⟨areaIndex (1,7,9),true,(104931/1000000)⟩, ⟨areaIndex (2,5,7),true,(34019/200000)⟩,
   ⟨areaIndex (0,8,9),true,(481/5000)⟩, ⟨areaIndex (3,5,9),true,(105357/1000000)⟩, ⟨areaIndex (2,5,8),true,(137849/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(108583/1000000)⟩, ⟨areaIndex (1,5,8),true,(151227/1000000)⟩, ⟨areaIndex (0,2,5),true,(3877/40000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[38, 3, 124],⟨areaIndex (0,1,3),true,(13977/40000)⟩⟩, .regular ⟨.polynomial 52,[39, 131, 5],⟨areaIndex (0,1,9),true,(70873/200000)⟩⟩,
   .regular ⟨.polynomial 53,[134, 8, 96],⟨areaIndex (0,5,9),true,(1411/5000)⟩⟩, .regular ⟨.polynomial 19,[124, 13, 101],⟨areaIndex (1,4,5),true,(337227/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[43, 8, 48],⟨areaIndex (1,8,9),true,(167603/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 118, 37],⟨areaIndex (2,3,4),true,(8929/25000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 47, 52],⟨areaIndex (2,3,8),true,(160973/500000)⟩⟩, .regular ⟨.polynomial 22,[119, 15, 105],⟨areaIndex (2,4,5),true,(323849/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[121, 50, 8],⟨areaIndex (2,4,9),true,(16299/40000)⟩⟩, .regular ⟨.polynomial 26,[29],⟨areaIndex (0,1,3),false,(699203/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,3,4),false,(26023/40000)⟩⟩, .regular ⟨.polynomial 27,[33],⟨areaIndex (1,3,4),false,(673787/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(673787/1000000)⟩, ⟨areaIndex (0,3,4),false,(26023/40000)⟩, ⟨areaIndex (0,1,3),false,(699203/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(16299/40000)⟩, ⟨areaIndex (2,4,5),true,(323849/1000000)⟩, ⟨areaIndex (2,3,8),true,(160973/500000)⟩,
   ⟨areaIndex (2,3,4),true,(8929/25000)⟩, ⟨areaIndex (1,8,9),true,(167603/500000)⟩, ⟨areaIndex (1,4,5),true,(337227/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(1411/5000)⟩, ⟨areaIndex (0,1,9),true,(70873/200000)⟩, ⟨areaIndex (0,1,3),true,(13977/40000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,9),false,(676151/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(23701/40000)⟩⟩,
   .regular ⟨.polynomial 29,[23],⟨areaIndex (2,5,9),false,(891417/1000000)⟩⟩, .regular ⟨.polynomial 29,[39],⟨areaIndex (4,5,9),false,(151613/500000)⟩⟩,
   .support 55 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [150, 5] ⟨areaIndex (0,3,7),true,(10157/100000)⟩, .support 30 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [116, 50] ⟨areaIndex (4,5,9),true,(60781/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[110, 60, 148, 20, 154, 11, 118],⟨areaIndex (3,7,8),true,(773/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[110, 123, 151, 155, 149, 120, 34],⟨areaIndex (7,8,9),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[109, 36, 56, 144, 146, 135, 44],⟨areaIndex (2,7,9),true,(37427/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[109, 119, 31, 142, 148, 134, 26],⟨areaIndex (2,7,8),true,(25283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[9, 22, 1, 135, 167, 44, 20],⟨areaIndex (0,1,7),true,(36117/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[10, 23, 2, 136, 37, 19, 48],⟨areaIndex (1,5,7),true,(241487/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(241487/1000000)⟩, ⟨areaIndex (0,1,7),true,(36117/200000)⟩, ⟨areaIndex (2,7,8),true,(25283/250000)⟩,
   ⟨areaIndex (2,7,9),true,(37427/250000)⟩, ⟨areaIndex (7,8,9),true,(11473/100000)⟩, ⟨areaIndex (3,7,8),true,(773/6250)⟩,
   ⟨areaIndex (4,5,9),true,(60781/500000)⟩, ⟨areaIndex (0,3,7),true,(10157/100000)⟩, ⟨areaIndex (4,5,9),false,(151613/500000)⟩,
   ⟨areaIndex (2,5,9),false,(891417/1000000)⟩, ⟨areaIndex (2,4,5),false,(23701/40000)⟩, ⟨areaIndex (2,4,9),false,(676151/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[11, 24, 3, 137, 52, 145, 19],⟨areaIndex (1,7,8),true,(126907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[12, 25, 4, 138, 11, 9],⟨areaIndex (4,5,7),false,(210771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[13, 26, 5, 139, 11, 8],⟨areaIndex (5,7,9),false,(544523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[12, 42, 6, 32, 21, 134, 133],⟨areaIndex (3,4,7),true,(181501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[13, 122, 45, 36, 22, 135, 134],⟨areaIndex (3,4,8),true,(120559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 125, 126, 127, 51, 172, 6],⟨areaIndex (0,1,8),true,(81887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 126, 127, 128, 51, 41, 32],⟨areaIndex (0,2,8),true,(152707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 127, 128, 129, 159, 45, 158],⟨areaIndex (1,2,8),true,(23983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 128, 129, 130, 138, 39, 133],⟨areaIndex (3,8,9),true,(47863/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 13, 127, 129, 38, 57],⟨areaIndex (2,5,8),true,(74027/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 130],⟨areaIndex (1,3,5),true,(726757/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 131],⟨areaIndex (1,5,9),true,(726757/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(726757/1000000)⟩, ⟨areaIndex (1,3,5),true,(726757/1000000)⟩, ⟨areaIndex (2,5,8),true,(74027/500000)⟩,
   ⟨areaIndex (3,8,9),true,(47863/500000)⟩, ⟨areaIndex (1,2,8),true,(23983/250000)⟩, ⟨areaIndex (0,2,8),true,(152707/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(81887/500000)⟩, ⟨areaIndex (3,4,8),true,(120559/1000000)⟩, ⟨areaIndex (3,4,7),true,(181501/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(544523/1000000)⟩, ⟨areaIndex (4,5,7),false,(210771/500000)⟩, ⟨areaIndex (1,7,8),true,(126907/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 56,[14, 132],⟨areaIndex (2,3,5),true,(350491/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 133],⟨areaIndex (2,5,9),true,(350491/500000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 21, 162],⟨areaIndex (0,1,3),true,(75031/200000)⟩⟩, .regular ⟨.polynomial 37,[9, 172, 160],⟨areaIndex (0,1,4),true,(174887/500000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 173, 152],⟨areaIndex (0,2,4),true,(338707/1000000)⟩⟩, .regular ⟨.polynomial 39,[177, 174, 12],⟨areaIndex (0,3,4),true,(306559/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[43, 155, 14],⟨areaIndex (2,3,4),true,(380269/1000000)⟩⟩, .regular ⟨.polynomial 41,[155, 9, 141],⟨areaIndex (2,4,5),true,(167027/500000)⟩⟩,
   .regular ⟨.polynomial 57,[157, 23, 44],⟨areaIndex (2,4,9),true,(50967/125000)⟩⟩, .regular ⟨.polynomial 43,[149, 26, 141],⟨areaIndex (3,5,7),true,(3871/12500)⟩⟩,
   .regular ⟨.polynomial 44,[142, 140, 26],⟨areaIndex (5,7,9),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 58,[192, 12, 190, 176, 37],⟨areaIndex (1,2,5),true,(54517/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(54517/500000)⟩, ⟨areaIndex (5,7,9),true,(30073/100000)⟩, ⟨areaIndex (3,5,7),true,(3871/12500)⟩,
   ⟨areaIndex (2,4,9),true,(50967/125000)⟩, ⟨areaIndex (2,4,5),true,(167027/500000)⟩, ⟨areaIndex (2,3,4),true,(380269/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(306559/1000000)⟩, ⟨areaIndex (0,2,4),true,(338707/1000000)⟩, ⟨areaIndex (0,1,4),true,(174887/500000)⟩,
   ⟨areaIndex (0,1,3),true,(75031/200000)⟩, ⟨areaIndex (2,5,9),true,(350491/500000)⟩, ⟨areaIndex (2,3,5),true,(350491/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 59,[193, 3, 7, 174, 140],⟨areaIndex (1,2,4),true,(100027/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 28, 162, 11, 36],⟨areaIndex (2,5,7),true,(85189/500000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 156, 8, 172, 38],⟨areaIndex (0,3,9),true,(47047/500000)⟩⟩, .regular ⟨.polynomial 45,[16, 157, 173, 158, 39],⟨areaIndex (3,5,9),true,(113147/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[195, 14, 49, 4, 139],⟨areaIndex (0,2,5),true,(98469/1000000)⟩⟩, .regular ⟨.polynomial 61,[140, 39, 5, 35, 15],⟨areaIndex (1,4,5),false,(804831/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[30, 148, 18, 150, 27],⟨areaIndex (1,5,8),true,(20671/125000)⟩⟩, .regular ⟨.polynomial 7,[5, 149, 17, 151, 28],⟨areaIndex (2,5,8),true,(148821/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 25, 18, 192, 171, 188, 106],⟨areaIndex (0,8,9),true,(100461/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 181, 156, 186, 170, 22, 45],⟨areaIndex (2,5,7),true,(5779/31250)⟩⟩,
   .regular ⟨.polynomial 48,[6, 185, 20, 182, 173, 34, 108],⟨areaIndex (1,7,9),true,(54119/500000)⟩⟩, .regular ⟨.polynomial 49,[160, 18, 189, 16, 8, 172, 46],⟨areaIndex (0,3,7),true,(13979/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(13979/125000)⟩, ⟨areaIndex (1,7,9),true,(54119/500000)⟩, ⟨areaIndex (2,5,7),true,(5779/31250)⟩,
   ⟨areaIndex (0,8,9),true,(100461/1000000)⟩, ⟨areaIndex (2,5,8),true,(148821/1000000)⟩, ⟨areaIndex (1,5,8),true,(20671/125000)⟩,
   ⟨areaIndex (1,4,5),false,(804831/1000000)⟩, ⟨areaIndex (0,2,5),true,(98469/1000000)⟩, ⟨areaIndex (3,5,9),true,(113147/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(47047/500000)⟩, ⟨areaIndex (2,5,7),true,(85189/500000)⟩, ⟨areaIndex (1,2,4),true,(100027/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 62,[156, 15, 154, 173, 13, 172, 46],⟨areaIndex (7,8,9),true,(62897/500000)⟩⟩, .regular ⟨.polynomial 50,[22, 174, 19, 188, 21, 62, 49],⟨areaIndex (0,2,7),true,(149/1000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 163, 24, 186, 188, 16, 149],⟨areaIndex (2,3,7),true,(53427/500000)⟩⟩, .regular ⟨.polynomial 16,[20, 16, 170, 42, 19, 164, 113],⟨areaIndex (4,7,9),true,(175687/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[41, 194, 5],⟨areaIndex (0,1,9),true,(381823/1000000)⟩⟩, .regular ⟨.polynomial 53,[197, 8, 159],⟨areaIndex (0,5,9),true,(286461/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[187, 11, 164],⟨areaIndex (1,4,5),true,(43921/125000)⟩⟩, .regular ⟨.polynomial 54,[42, 8, 6],⟨areaIndex (1,8,9),true,(360939/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 181, 40],⟨areaIndex (2,3,4),true,(76271/200000)⟩⟩, .regular ⟨.polynomial 21,[6, 47, 50],⟨areaIndex (2,3,8),true,(165833/500000)⟩⟩,
   .regular ⟨.polynomial 22,[182, 14, 168],⟨areaIndex (2,4,5),true,(334821/1000000)⟩⟩, .regular ⟨.polynomial 23,[184, 50, 7],⟨areaIndex (2,4,9),true,(83679/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(83679/200000)⟩, ⟨areaIndex (2,4,5),true,(334821/1000000)⟩, ⟨areaIndex (2,3,8),true,(165833/500000)⟩,
   ⟨areaIndex (2,3,4),true,(76271/200000)⟩, ⟨areaIndex (1,8,9),true,(360939/1000000)⟩, ⟨areaIndex (1,4,5),true,(43921/125000)⟩,
   ⟨areaIndex (0,5,9),true,(286461/1000000)⟩, ⟨areaIndex (0,1,9),true,(381823/1000000)⟩, ⟨areaIndex (4,7,9),true,(175687/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53427/500000)⟩, ⟨areaIndex (0,2,7),true,(149/1000)⟩, ⟨areaIndex (7,8,9),true,(62897/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[50, 51, 11],⟨areaIndex (2,8,9),true,(188317/500000)⟩⟩, .regular ⟨.polynomial 63,[169, 167, 12],⟨areaIndex (5,7,9),true,(155897/500000)⟩⟩,
   .regular ⟨.polynomial 26,[32],⟨areaIndex (0,1,3),false,(693441/1000000)⟩⟩, .regular ⟨.polynomial 27,[35],⟨areaIndex (1,3,4),false,(325113/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,9),false,(665179/1000000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,5),false,(116321/200000)⟩⟩,
   .regular ⟨.polynomial 29,[60],⟨areaIndex (2,5,9),false,(439219/500000)⟩⟩, .regular ⟨.polynomial 29,[41],⟨areaIndex (4,5,9),false,(149509/500000)⟩⟩,
   .support 64 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [6, 54] ⟨areaIndex (4,7,9),true,(91657/500000)⟩, .support 30 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [180, 54] ⟨areaIndex (4,5,9),true,(130493/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[174, 61, 212, 20, 218, 12, 49],⟨areaIndex (3,7,8),true,(125567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[172, 37, 59, 207, 209, 198, 45],⟨areaIndex (2,7,9),true,(150103/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(150103/1000000)⟩, ⟨areaIndex (3,7,8),true,(125567/1000000)⟩, ⟨areaIndex (4,5,9),true,(130493/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(91657/500000)⟩, ⟨areaIndex (4,5,9),false,(149509/500000)⟩, ⟨areaIndex (2,5,9),false,(439219/500000)⟩,
   ⟨areaIndex (2,4,5),false,(116321/200000)⟩, ⟨areaIndex (2,4,9),false,(665179/1000000)⟩, ⟨areaIndex (1,3,4),false,(325113/500000)⟩,
   ⟨areaIndex (0,1,3),false,(693441/1000000)⟩, ⟨areaIndex (5,7,9),true,(155897/500000)⟩, ⟨areaIndex (2,8,9),true,(188317/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[30, 182, 29, 205, 211, 197, 26],⟨areaIndex (2,7,8),true,(51811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[8, 4, 1, 198, 230, 45, 20],⟨areaIndex (0,1,7),true,(47831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[9, 5, 2, 199, 38, 19, 50],⟨areaIndex (1,5,7),true,(250083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[10, 6, 3, 200, 55, 208, 19],⟨areaIndex (1,7,8),true,(131269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[11, 7, 4, 201, 10, 8],⟨areaIndex (4,5,7),false,(410853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[12, 8, 5, 202, 10, 7],⟨areaIndex (5,7,9),false,(527949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[11, 16, 6, 32, 21, 197, 196],⟨areaIndex (3,4,7),true,(195349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[12, 185, 18, 35, 22, 198, 197],⟨areaIndex (3,4,8),true,(15441/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 186, 19, 36, 55, 40],⟨areaIndex (3,5,8),true,(93381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 189, 190, 191, 53, 236, 7],⟨areaIndex (0,1,8),true,(173379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 190, 191, 192, 53, 41, 32],⟨areaIndex (0,2,8),true,(82143/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 191, 192, 193, 46, 47, 222],⟨areaIndex (1,2,8),true,(4911/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(4911/50000)⟩, ⟨areaIndex (0,2,8),true,(82143/500000)⟩, ⟨areaIndex (0,1,8),true,(173379/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93381/1000000)⟩, ⟨areaIndex (3,4,8),true,(15441/125000)⟩, ⟨areaIndex (3,4,7),true,(195349/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(527949/1000000)⟩, ⟨areaIndex (4,5,7),false,(410853/1000000)⟩, ⟨areaIndex (1,7,8),true,(131269/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(250083/1000000)⟩, ⟨areaIndex (0,1,7),true,(47831/250000)⟩, ⟨areaIndex (2,7,8),true,(51811/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 35, 190, 192, 38, 58],⟨areaIndex (2,5,8),true,(19507/125000)⟩⟩, .regular ⟨.polynomial 33,[9, 193],⟨areaIndex (1,3,5),true,(731119/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 194],⟨areaIndex (1,5,9),true,(731119/1000000)⟩⟩, .regular ⟨.polynomial 56,[14, 195],⟨areaIndex (2,3,5),true,(43967/62500)⟩⟩,
   .regular ⟨.polynomial 35,[15, 196],⟨areaIndex (2,5,9),true,(43967/62500)⟩⟩, .regular ⟨.polynomial 36,[15, 41, 225],⟨areaIndex (0,1,3),true,(99039/250000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 235, 223],⟨areaIndex (0,1,4),true,(359379/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 236, 215],⟨areaIndex (0,2,4),true,(175143/500000)⟩⟩,
   .regular ⟨.polynomial 39,[240, 237, 12],⟨areaIndex (0,3,4),true,(38691/125000)⟩⟩, .regular ⟨.polynomial 40,[42, 218, 14],⟨areaIndex (2,3,4),true,(395203/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[218, 9, 204],⟨areaIndex (2,4,5),true,(42757/125000)⟩⟩, .regular ⟨.polynomial 57,[220, 23, 26],⟨areaIndex (2,4,9),true,(426417/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(426417/1000000)⟩, ⟨areaIndex (2,4,5),true,(42757/125000)⟩, ⟨areaIndex (2,3,4),true,(395203/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(38691/125000)⟩, ⟨areaIndex (0,2,4),true,(175143/500000)⟩, ⟨areaIndex (0,1,4),true,(359379/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(99039/250000)⟩, ⟨areaIndex (2,5,9),true,(43967/62500)⟩, ⟨areaIndex (2,3,5),true,(43967/62500)⟩,
   ⟨areaIndex (1,5,9),true,(731119/1000000)⟩, ⟨areaIndex (1,3,5),true,(731119/1000000)⟩, ⟨areaIndex (2,5,8),true,(19507/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[15, 25, 204],⟨areaIndex (3,5,7),true,(77987/250000)⟩⟩, .regular ⟨.polynomial 58,[254, 11, 252, 238, 34],⟨areaIndex (1,2,5),true,(4421/40000)⟩⟩,
   .regular ⟨.polynomial 59,[255, 2, 6, 236, 202],⟨areaIndex (1,2,4),true,(52041/500000)⟩⟩, .regular ⟨.polynomial 60,[9, 217, 6, 233, 35],⟨areaIndex (0,3,9),true,(25233/250000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 218, 234, 219, 36],⟨areaIndex (3,5,9),true,(117871/1000000)⟩⟩, .regular ⟨.polynomial 3,[256, 12, 47, 3, 200],⟨areaIndex (0,2,5),true,(49811/500000)⟩⟩,
   .regular ⟨.polynomial 61,[201, 36, 4, 32, 13],⟨areaIndex (1,4,5),false,(392597/500000)⟩⟩, .regular ⟨.polynomial 5,[28, 209, 16, 211, 25],⟨areaIndex (1,5,8),true,(86421/500000)⟩⟩,
   .regular ⟨.polynomial 65,[16, 210, 19, 3, 37],⟨areaIndex (3,5,8),true,(11927/125000)⟩⟩, .regular ⟨.polynomial 7,[59, 211, 16, 213, 27],⟨areaIndex (2,5,8),true,(78247/500000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 23, 17, 254, 233, 250, 168],⟨areaIndex (0,8,9),true,(103017/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 243, 218, 248, 232, 21, 43],⟨areaIndex (2,5,7),true,(193397/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(193397/1000000)⟩, ⟨areaIndex (0,8,9),true,(103017/1000000)⟩, ⟨areaIndex (2,5,8),true,(78247/500000)⟩,
   ⟨areaIndex (3,5,8),true,(11927/125000)⟩, ⟨areaIndex (1,5,8),true,(86421/500000)⟩, ⟨areaIndex (1,4,5),false,(392597/500000)⟩,
   ⟨areaIndex (0,2,5),true,(49811/500000)⟩, ⟨areaIndex (3,5,9),true,(117871/1000000)⟩, ⟨areaIndex (0,3,9),true,(25233/250000)⟩,
   ⟨areaIndex (1,2,4),true,(52041/500000)⟩, ⟨areaIndex (1,2,5),true,(4421/40000)⟩, ⟨areaIndex (3,5,7),true,(77987/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 48,[7, 247, 19, 244, 235, 33, 170],⟨areaIndex (1,7,9),true,(109859/1000000)⟩⟩, .regular ⟨.polynomial 49,[222, 17, 251, 15, 9, 234, 44],⟨areaIndex (0,3,7),true,(118339/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 234, 218, 16, 5, 235, 44],⟨areaIndex (3,7,8),true,(32083/250000)⟩⟩, .regular ⟨.polynomial 62,[219, 15, 217, 236, 49, 235, 45],⟨areaIndex (7,8,9),true,(8307/62500)⟩⟩,
   .regular ⟨.polynomial 50,[22, 237, 19, 251, 21, 61, 48],⟨areaIndex (0,2,7),true,(15999/100000)⟩⟩, .regular ⟨.polynomial 15,[15, 44, 26, 238, 251, 224, 46],⟨areaIndex (1,4,7),true,(26001/200000)⟩⟩,
   .regular ⟨.polynomial 67,[255, 52, 250, 25, 253, 13, 213],⟨areaIndex (2,3,7),true,(108137/1000000)⟩⟩, .regular ⟨.polynomial 16,[21, 53, 234, 43, 20, 228, 177],⟨areaIndex (4,7,9),true,(2329/12500)⟩⟩,
   .regular ⟨.polynomial 52,[42, 258, 7],⟨areaIndex (0,1,9),true,(394183/1000000)⟩⟩, .regular ⟨.polynomial 53,[261, 10, 223],⟨areaIndex (0,5,9),true,(289017/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[251, 14, 228],⟨areaIndex (1,4,5),true,(179421/500000)⟩⟩, .regular ⟨.polynomial 54,[43, 10, 7],⟨areaIndex (1,8,9),true,(9351/25000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(9351/25000)⟩, ⟨areaIndex (1,4,5),true,(179421/500000)⟩, ⟨areaIndex (0,5,9),true,(289017/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(394183/1000000)⟩, ⟨areaIndex (4,7,9),true,(2329/12500)⟩, ⟨areaIndex (2,3,7),true,(108137/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(26001/200000)⟩, ⟨areaIndex (0,2,7),true,(15999/100000)⟩, ⟨areaIndex (7,8,9),true,(8307/62500)⟩,
   ⟨areaIndex (3,7,8),true,(32083/250000)⟩, ⟨areaIndex (0,3,7),true,(118339/1000000)⟩, ⟨areaIndex (1,7,9),true,(109859/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[5, 245, 41],⟨areaIndex (2,3,4),true,(198243/500000)⟩⟩, .regular ⟨.polynomial 22,[245, 15, 231],⟨areaIndex (2,4,5),true,(171247/500000)⟩⟩,
   .regular ⟨.polynomial 23,[247, 50, 6],⟨areaIndex (2,4,9),true,(429423/1000000)⟩⟩, .regular ⟨.polynomial 25,[50, 51, 11],⟨areaIndex (2,8,9),true,(386637/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[19, 13, 232],⟨areaIndex (3,5,7),true,(79187/250000)⟩⟩, .regular ⟨.polynomial 63,[233, 231, 13],⟨areaIndex (5,7,9),true,(4983/15625)⟩⟩,
   .regular ⟨.polynomial 26,[33],⟨areaIndex (0,1,3),false,(86309/125000)⟩⟩, .regular ⟨.polynomial 27,[36],⟨areaIndex (1,3,4),false,(640621/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,9),false,(328753/500000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(570577/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[60],⟨areaIndex (2,5,9),false,(869507/1000000)⟩⟩, .regular ⟨.polynomial 29,[42],⟨areaIndex (4,5,9),false,(18533/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(18533/62500)⟩, ⟨areaIndex (2,5,9),false,(869507/1000000)⟩, ⟨areaIndex (2,4,5),false,(570577/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(328753/500000)⟩, ⟨areaIndex (1,3,4),false,(640621/1000000)⟩, ⟨areaIndex (0,1,3),false,(86309/125000)⟩,
   ⟨areaIndex (5,7,9),true,(4983/15625)⟩, ⟨areaIndex (3,5,7),true,(79187/250000)⟩, ⟨areaIndex (2,8,9),true,(386637/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(429423/1000000)⟩, ⟨areaIndex (2,4,5),true,(171247/500000)⟩, ⟨areaIndex (2,3,4),true,(198243/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 64 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [6, 55] ⟨areaIndex (4,7,9),true,(190831/1000000)⟩, .support 30 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [244, 55] ⟨areaIndex (4,5,9),true,(135013/1000000)⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[235, 9, 59, 270, 272, 261, 45],⟨areaIndex (2,7,9),true,(150337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[32, 245, 31, 268, 274, 260, 27],⟨areaIndex (2,7,8),true,(104891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[7, 3, 1, 261, 293, 45, 19],⟨areaIndex (0,1,7),true,(196507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 4, 2, 262, 39, 18, 50],⟨areaIndex (1,5,7),true,(255081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[9, 5, 3, 263, 54, 271, 18],⟨areaIndex (1,7,8),true,(67133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[10, 6, 4, 264, 9, 7],⟨areaIndex (4,5,7),false,(200677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[11, 7, 5, 265, 9, 6],⟨areaIndex (5,7,9),false,(12921/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[10, 15, 6, 33, 20, 260, 259],⟨areaIndex (3,4,7),true,(20431/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[11, 248, 18, 36, 21, 261, 260],⟨areaIndex (3,4,8),true,(6273/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[12, 249, 19, 37, 55, 42],⟨areaIndex (3,5,8),true,(19291/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(19291/200000)⟩, ⟨areaIndex (3,4,8),true,(6273/50000)⟩, ⟨areaIndex (3,4,7),true,(20431/100000)⟩,
   ⟨areaIndex (5,7,9),false,(12921/25000)⟩, ⟨areaIndex (4,5,7),false,(200677/500000)⟩, ⟨areaIndex (1,7,8),true,(67133/500000)⟩,
   ⟨areaIndex (1,5,7),true,(255081/1000000)⟩, ⟨areaIndex (0,1,7),true,(196507/1000000)⟩, ⟨areaIndex (2,7,8),true,(104891/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(150337/1000000)⟩, ⟨areaIndex (4,5,9),true,(135013/1000000)⟩, ⟨areaIndex (4,7,9),true,(190831/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 252, 253, 254, 53, 299, 7],⟨areaIndex (0,1,8),true,(44677/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 253, 254, 255, 53, 43, 32],⟨areaIndex (0,2,8),true,(42923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 254, 255, 256, 47, 48, 285],⟨areaIndex (1,2,8),true,(24907/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 35, 253, 255, 39, 58],⟨areaIndex (2,5,8),true,(80691/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 256],⟨areaIndex (1,3,5),true,(183529/250000)⟩⟩, .regular ⟨.polynomial 34,[10, 257],⟨areaIndex (1,5,9),true,(183529/250000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 258],⟨areaIndex (2,3,5),true,(704741/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 259],⟨areaIndex (2,5,9),true,(704741/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 42, 288],⟨areaIndex (0,1,3),true,(203923/500000)⟩⟩, .regular ⟨.polynomial 37,[8, 298, 286],⟨areaIndex (0,1,4),true,(91177/250000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 299, 278],⟨areaIndex (0,2,4),true,(89423/250000)⟩⟩, .regular ⟨.polynomial 39,[303, 300, 12],⟨areaIndex (0,3,4),true,(15573/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(15573/50000)⟩, ⟨areaIndex (0,2,4),true,(89423/250000)⟩, ⟨areaIndex (0,1,4),true,(91177/250000)⟩,
   ⟨areaIndex (0,1,3),true,(203923/500000)⟩, ⟨areaIndex (2,5,9),true,(704741/1000000)⟩, ⟨areaIndex (2,3,5),true,(704741/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(183529/250000)⟩, ⟨areaIndex (1,3,5),true,(183529/250000)⟩, ⟨areaIndex (2,5,8),true,(80691/500000)⟩,
   ⟨areaIndex (1,2,8),true,(24907/250000)⟩, ⟨areaIndex (0,2,8),true,(42923/250000)⟩, ⟨areaIndex (0,1,8),true,(44677/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 69,[292, 42, 14],⟨areaIndex (1,3,4),true,(85463/200000)⟩⟩, .regular ⟨.polynomial 40,[42, 282, 15],⟨areaIndex (2,3,4),true,(405447/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[282, 10, 268],⟨areaIndex (2,4,5),true,(173691/500000)⟩⟩, .regular ⟨.polynomial 57,[284, 24, 26],⟨areaIndex (2,4,9),true,(54271/125000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 49, 268],⟨areaIndex (3,5,7),true,(317787/1000000)⟩⟩, .regular ⟨.polynomial 70,[318, 4, 7, 302, 34],⟨areaIndex (1,2,4),true,(106677/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[319, 13, 317, 303, 35],⟨areaIndex (1,2,5),true,(27851/250000)⟩⟩, .regular ⟨.polynomial 60,[10, 281, 7, 297, 35],⟨areaIndex (0,3,9),true,(52211/500000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 282, 298, 283, 36],⟨areaIndex (3,5,9),true,(120073/1000000)⟩⟩, .regular ⟨.polynomial 3,[320, 13, 47, 2, 264],⟨areaIndex (0,2,5),true,(50147/500000)⟩⟩,
   .regular ⟨.polynomial 61,[265, 36, 3, 32, 14],⟨areaIndex (1,4,5),false,(383827/500000)⟩⟩, .regular ⟨.polynomial 5,[29, 273, 17, 275, 26],⟨areaIndex (1,5,8),true,(35599/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(35599/200000)⟩, ⟨areaIndex (1,4,5),false,(383827/500000)⟩, ⟨areaIndex (0,2,5),true,(50147/500000)⟩,
   ⟨areaIndex (3,5,9),true,(120073/1000000)⟩, ⟨areaIndex (0,3,9),true,(52211/500000)⟩, ⟨areaIndex (1,2,5),true,(27851/250000)⟩,
   ⟨areaIndex (1,2,4),true,(106677/1000000)⟩, ⟨areaIndex (3,5,7),true,(317787/1000000)⟩, ⟨areaIndex (2,4,9),true,(54271/125000)⟩,
   ⟨areaIndex (2,4,5),true,(173691/500000)⟩, ⟨areaIndex (2,3,4),true,(405447/1000000)⟩, ⟨areaIndex (1,3,4),true,(85463/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 65,[17, 274, 20, 3, 37],⟨areaIndex (3,5,8),true,(48831/500000)⟩⟩, .regular ⟨.polynomial 7,[61, 275, 17, 277, 28],⟨areaIndex (2,5,8),true,(16161/100000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 24, 18, 318, 297, 314, 232],⟨areaIndex (0,8,9),true,(52263/500000)⟩⟩, .regular ⟨.polynomial 8,[12, 307, 282, 312, 296, 22, 43],⟨areaIndex (2,5,7),true,(39501/200000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 311, 20, 308, 299, 34, 234],⟨areaIndex (1,7,9),true,(110727/1000000)⟩⟩, .regular ⟨.polynomial 49,[286, 18, 315, 15, 9, 298, 44],⟨areaIndex (0,3,7),true,(12271/100000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 298, 282, 16, 5, 299, 44],⟨areaIndex (3,7,8),true,(669/5000)⟩⟩, .regular ⟨.polynomial 62,[283, 15, 281, 300, 49, 299, 45],⟨areaIndex (7,8,9),true,(27581/200000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 301, 20, 315, 22, 61, 48],⟨areaIndex (0,2,7),true,(33197/200000)⟩⟩, .regular ⟨.polynomial 67,[318, 51, 313, 25, 316, 12, 276],⟨areaIndex (2,3,7),true,(109147/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 52, 297, 43, 19, 291, 240],⟨areaIndex (4,7,9),true,(96797/500000)⟩⟩, .regular ⟨.polynomial 52,[42, 321, 6],⟨areaIndex (0,1,9),true,(200117/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(200117/500000)⟩, ⟨areaIndex (4,7,9),true,(96797/500000)⟩, ⟨areaIndex (2,3,7),true,(109147/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(33197/200000)⟩, ⟨areaIndex (7,8,9),true,(27581/200000)⟩, ⟨areaIndex (3,7,8),true,(669/5000)⟩,
   ⟨areaIndex (0,3,7),true,(12271/100000)⟩, ⟨areaIndex (1,7,9),true,(110727/1000000)⟩, ⟨areaIndex (2,5,7),true,(39501/200000)⟩,
   ⟨areaIndex (0,8,9),true,(52263/500000)⟩, ⟨areaIndex (2,5,8),true,(16161/100000)⟩, ⟨areaIndex (3,5,8),true,(48831/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 53,[324, 9, 286],⟨areaIndex (0,5,9),true,(145263/500000)⟩⟩, .regular ⟨.polynomial 19,[314, 13, 291],⟨areaIndex (1,4,5),true,(72799/200000)⟩⟩,
   .regular ⟨.polynomial 54,[43, 9, 6],⟨areaIndex (1,8,9),true,(191449/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 308, 41],⟨areaIndex (2,3,4),true,(406457/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[308, 14, 294],⟨areaIndex (2,4,5),true,(34761/100000)⟩⟩, .regular ⟨.polynomial 23,[310, 50, 6],⟨areaIndex (2,4,9),true,(436931/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[50, 51, 10],⟨areaIndex (2,8,9),true,(393133/1000000)⟩⟩, .regular ⟨.polynomial 68,[18, 12, 295],⟨areaIndex (3,5,7),true,(162231/500000)⟩⟩,
   .regular ⟨.polynomial 63,[296, 294, 12],⟨areaIndex (5,7,9),true,(64781/200000)⟩⟩, .regular ⟨.polynomial 26,[33],⟨areaIndex (0,1,3),false,(34427/50000)⟩⟩,
   .regular ⟨.polynomial 27,[36],⟨areaIndex (1,3,4),false,(158823/250000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,9),false,(65239/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(65239/100000)⟩, ⟨areaIndex (1,3,4),false,(158823/250000)⟩, ⟨areaIndex (0,1,3),false,(34427/50000)⟩,
   ⟨areaIndex (5,7,9),true,(64781/200000)⟩, ⟨areaIndex (3,5,7),true,(162231/500000)⟩, ⟨areaIndex (2,8,9),true,(393133/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(436931/1000000)⟩, ⟨areaIndex (2,4,5),true,(34761/100000)⟩, ⟨areaIndex (2,3,4),true,(406457/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(191449/500000)⟩, ⟨areaIndex (1,4,5),true,(72799/200000)⟩, ⟨areaIndex (0,5,9),true,(145263/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(563069/1000000)⟩⟩, .regular ⟨.polynomial 29,[59],⟨areaIndex (2,5,9),false,(864987/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[42],⟨areaIndex (4,5,9),false,(295259/1000000)⟩⟩, .support 64 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [6, 55] ⟨areaIndex (4,7,9),true,(196827/1000000)⟩,
   .support 30 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [307, 55] ⟨areaIndex (4,5,9),true,(138043/1000000)⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[298, 9, 59, 333, 335, 324, 45],⟨areaIndex (2,7,9),true,(18807/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[31, 308, 30, 331, 337, 323, 26],⟨areaIndex (2,7,8),true,(5283/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[7, 3, 1, 324, 356, 45, 19],⟨areaIndex (0,1,7),true,(199459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 4, 2, 325, 37, 18, 50],⟨areaIndex (1,5,7),true,(129213/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[9, 5, 3, 326, 54, 334, 18],⟨areaIndex (1,7,8),true,(5453/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[10, 6, 4, 327, 9, 7],⟨areaIndex (4,5,7),false,(98759/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[11, 7, 5, 328, 9, 6],⟨areaIndex (5,7,9),false,(12759/25000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(12759/25000)⟩, ⟨areaIndex (4,5,7),false,(98759/250000)⟩, ⟨areaIndex (1,7,8),true,(5453/40000)⟩,
   ⟨areaIndex (1,5,7),true,(129213/500000)⟩, ⟨areaIndex (0,1,7),true,(199459/1000000)⟩, ⟨areaIndex (2,7,8),true,(5283/50000)⟩,
   ⟨areaIndex (2,7,9),true,(18807/125000)⟩, ⟨areaIndex (4,5,9),true,(138043/1000000)⟩, ⟨areaIndex (4,7,9),true,(196827/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(295259/1000000)⟩, ⟨areaIndex (2,5,9),false,(864987/1000000)⟩, ⟨areaIndex (2,4,5),false,(563069/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[10, 15, 6, 32, 10],⟨areaIndex (2,5,7),false,(195313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[11, 16, 7, 33, 21, 324, 323],⟨areaIndex (3,4,7),true,(210377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[12, 312, 19, 36, 22, 325, 324],⟨areaIndex (3,4,8),true,(126701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 313, 20, 37, 56, 42],⟨areaIndex (3,5,8),true,(24551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 316, 317, 318, 54, 363, 8],⟨areaIndex (0,1,8),true,(45507/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 317, 318, 319, 54, 43, 32],⟨areaIndex (0,2,8),true,(44089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[7, 318, 319, 320, 48, 47, 349],⟨areaIndex (1,2,8),true,(12569/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 35, 317, 319, 39, 59],⟨areaIndex (2,5,8),true,(164411/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 320],⟨areaIndex (1,3,5),true,(29447/40000)⟩⟩, .regular ⟨.polynomial 34,[11, 321],⟨areaIndex (1,5,9),true,(29447/40000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 322],⟨areaIndex (2,3,5),true,(70551/100000)⟩⟩, .regular ⟨.polynomial 35,[16, 323],⟨areaIndex (2,5,9),true,(70551/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(70551/100000)⟩, ⟨areaIndex (2,3,5),true,(70551/100000)⟩, ⟨areaIndex (1,5,9),true,(29447/40000)⟩,
   ⟨areaIndex (1,3,5),true,(29447/40000)⟩, ⟨areaIndex (2,5,8),true,(164411/1000000)⟩, ⟨areaIndex (1,2,8),true,(12569/125000)⟩,
   ⟨areaIndex (0,2,8),true,(44089/250000)⟩, ⟨areaIndex (0,1,8),true,(45507/250000)⟩, ⟨areaIndex (3,5,8),true,(24551/250000)⟩,
   ⟨areaIndex (3,4,8),true,(126701/1000000)⟩, ⟨areaIndex (3,4,7),true,(210377/1000000)⟩, ⟨areaIndex (2,5,7),false,(195313/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[16, 42, 352],⟨areaIndex (0,1,3),true,(415169/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 362, 350],⟨areaIndex (0,1,4),true,(92007/250000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 363, 342],⟨areaIndex (0,2,4),true,(90589/250000)⟩⟩, .regular ⟨.polynomial 39,[367, 364, 12],⟨areaIndex (0,3,4),true,(312701/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[42, 345, 14],⟨areaIndex (2,3,4),true,(103131/250000)⟩⟩, .regular ⟨.polynomial 41,[345, 9, 331],⟨areaIndex (2,4,5),true,(350411/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[347, 24, 26],⟨areaIndex (2,4,9),true,(440283/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 48, 331],⟨areaIndex (3,5,7),true,(81251/250000)⟩⟩,
   .regular ⟨.polynomial 58,[381, 11, 379, 365, 34],⟨areaIndex (1,2,5),true,(22399/200000)⟩⟩, .regular ⟨.polynomial 71,[0, 350, 364, 3, 20],⟨areaIndex (1,2,4),true,(110089/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 344, 6, 360, 35],⟨areaIndex (0,3,9),true,(13319/125000)⟩⟩, .regular ⟨.polynomial 45,[14, 345, 361, 346, 36],⟨areaIndex (3,5,9),true,(60691/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(60691/500000)⟩, ⟨areaIndex (0,3,9),true,(13319/125000)⟩, ⟨areaIndex (1,2,4),true,(110089/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(22399/200000)⟩, ⟨areaIndex (3,5,7),true,(81251/250000)⟩, ⟨areaIndex (2,4,9),true,(440283/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(350411/1000000)⟩, ⟨areaIndex (2,3,4),true,(103131/250000)⟩, ⟨areaIndex (0,3,4),true,(312701/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(90589/250000)⟩, ⟨areaIndex (0,1,4),true,(92007/250000)⟩, ⟨areaIndex (0,1,3),true,(415169/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 3,[383, 12, 47, 3, 327],⟨areaIndex (0,2,5),true,(25179/250000)⟩⟩, .regular ⟨.polynomial 61,[328, 36, 4, 32, 13],⟨areaIndex (1,4,5),false,(188963/250000)⟩⟩,
   .regular ⟨.polynomial 5,[29, 336, 16, 338, 26],⟨areaIndex (1,5,8),true,(4531/25000)⟩⟩, .regular ⟨.polynomial 65,[16, 337, 19, 3, 37],⟨areaIndex (3,5,8),true,(3957/40000)⟩⟩,
   .regular ⟨.polynomial 7,[60, 338, 16, 340, 28],⟨areaIndex (2,5,8),true,(164551/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 23, 17, 381, 360, 377, 295],⟨areaIndex (0,8,9),true,(105477/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 370, 345, 375, 359, 21, 43],⟨areaIndex (2,5,7),true,(199907/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 374, 19, 371, 362, 34, 297],⟨areaIndex (1,7,9),true,(111283/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[349, 17, 378, 15, 9, 361, 44],⟨areaIndex (0,3,7),true,(2513/20000)⟩⟩, .regular ⟨.polynomial 66,[13, 361, 345, 16, 5, 362, 44],⟨areaIndex (3,7,8),true,(138153/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[346, 15, 344, 363, 49, 362, 45],⟨areaIndex (7,8,9),true,(70789/500000)⟩⟩, .regular ⟨.polynomial 50,[22, 364, 19, 378, 21, 61, 48],⟨areaIndex (0,2,7),true,(169781/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(169781/1000000)⟩, ⟨areaIndex (7,8,9),true,(70789/500000)⟩, ⟨areaIndex (3,7,8),true,(138153/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(2513/20000)⟩, ⟨areaIndex (1,7,9),true,(111283/1000000)⟩, ⟨areaIndex (2,5,7),true,(199907/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(105477/1000000)⟩, ⟨areaIndex (2,5,8),true,(164551/1000000)⟩, ⟨areaIndex (3,5,8),true,(3957/40000)⟩,
   ⟨areaIndex (1,5,8),true,(4531/25000)⟩, ⟨areaIndex (1,4,5),false,(188963/250000)⟩, ⟨areaIndex (0,2,5),true,(25179/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 67,[381, 51, 376, 24, 379, 12, 339],⟨areaIndex (2,3,7),true,(54911/500000)⟩⟩, .regular ⟨.polynomial 16,[20, 52, 360, 43, 19, 354, 303],⟨areaIndex (4,7,9),true,(49669/250000)⟩⟩,
   .regular ⟨.polynomial 52,[42, 384, 6],⟨areaIndex (0,1,9),true,(201871/500000)⟩⟩, .regular ⟨.polynomial 53,[387, 9, 349],⟨areaIndex (0,5,9),true,(291477/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[377, 13, 354],⟨areaIndex (1,4,5),true,(9181/25000)⟩⟩, .regular ⟨.polynomial 54,[43, 9, 6],⟨areaIndex (1,8,9),true,(194593/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 371, 40],⟨areaIndex (2,3,4),true,(413199/1000000)⟩⟩, .regular ⟨.polynomial 22,[371, 14, 357],⟨areaIndex (2,4,5),true,(350551/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[373, 50, 6],⟨areaIndex (2,4,9),true,(110533/250000)⟩⟩, .regular ⟨.polynomial 25,[50, 51, 10],⟨areaIndex (2,8,9),true,(198847/500000)⟩⟩,
   .regular ⟨.polynomial 68,[18, 12, 358],⟨areaIndex (3,5,7),true,(165039/500000)⟩⟩, .regular ⟨.polynomial 63,[359, 357, 12],⟨areaIndex (5,7,9),true,(163789/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(163789/500000)⟩, ⟨areaIndex (3,5,7),true,(165039/500000)⟩, ⟨areaIndex (2,8,9),true,(198847/500000)⟩,
   ⟨areaIndex (2,4,9),true,(110533/250000)⟩, ⟨areaIndex (2,4,5),true,(350551/1000000)⟩, ⟨areaIndex (2,3,4),true,(413199/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(194593/500000)⟩, ⟨areaIndex (1,4,5),true,(9181/25000)⟩, ⟨areaIndex (0,5,9),true,(291477/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(201871/500000)⟩, ⟨areaIndex (4,7,9),true,(49669/250000)⟩, ⟨areaIndex (2,3,7),true,(54911/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[32],⟨areaIndex (0,1,3),false,(687299/1000000)⟩⟩, .regular ⟨.polynomial 27,[35],⟨areaIndex (1,3,4),false,(157993/250000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,9),false,(649449/1000000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(139467/250000)⟩⟩,
   .regular ⟨.polynomial 29,[59],⟨areaIndex (2,5,9),false,(861957/1000000)⟩⟩, .regular ⟨.polynomial 29,[41],⟨areaIndex (4,5,9),false,(29449/100000)⟩⟩,
   .support 64 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [6, 55] ⟨areaIndex (4,7,9),true,(100541/500000)⟩, .support 30 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [370, 55] ⟨areaIndex (4,5,9),true,(13981/100000)⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[361, 9, 59, 396, 398, 387, 44],⟨areaIndex (2,7,9),true,(2352/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[31, 371, 30, 394, 400, 386, 26],⟨areaIndex (2,7,8),true,(106153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[7, 3, 1, 387, 419, 44, 19],⟨areaIndex (0,1,7),true,(201243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 4, 2, 388, 38, 18, 49],⟨areaIndex (1,5,7),true,(32567/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(32567/125000)⟩, ⟨areaIndex (0,1,7),true,(201243/1000000)⟩, ⟨areaIndex (2,7,8),true,(106153/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(2352/15625)⟩, ⟨areaIndex (4,5,9),true,(13981/100000)⟩, ⟨areaIndex (4,7,9),true,(100541/500000)⟩,
   ⟨areaIndex (4,5,9),false,(29449/100000)⟩, ⟨areaIndex (2,5,9),false,(861957/1000000)⟩, ⟨areaIndex (2,4,5),false,(139467/250000)⟩,
   ⟨areaIndex (2,4,9),false,(649449/1000000)⟩, ⟨areaIndex (1,3,4),false,(157993/250000)⟩, ⟨areaIndex (0,1,3),false,(687299/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[9, 5, 3, 389, 53, 397, 18],⟨areaIndex (1,7,8),true,(137751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[10, 6, 4, 390, 9, 7],⟨areaIndex (4,5,7),false,(97713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[11, 7, 5, 391, 9, 6],⟨areaIndex (5,7,9),false,(506339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[10, 15, 6, 32, 10],⟨areaIndex (2,5,7),false,(383851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[11, 16, 7, 33, 21, 387, 386],⟨areaIndex (3,4,7),true,(6709/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[12, 375, 19, 36, 22, 388, 387],⟨areaIndex (3,4,8),true,(127547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 376, 20, 37, 55, 42],⟨areaIndex (3,5,8),true,(24823/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 379, 380, 381, 53, 426, 8],⟨areaIndex (0,1,8),true,(46049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 380, 381, 382, 53, 43, 32],⟨areaIndex (0,2,8),true,(44851/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[7, 381, 382, 383, 47, 48, 412],⟨areaIndex (1,2,8),true,(20317/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 35, 380, 382, 39, 58],⟨areaIndex (2,5,8),true,(166299/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 383],⟨areaIndex (1,3,5),true,(737601/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(737601/1000000)⟩, ⟨areaIndex (2,5,8),true,(166299/1000000)⟩, ⟨areaIndex (1,2,8),true,(20317/200000)⟩,
   ⟨areaIndex (0,2,8),true,(44851/250000)⟩, ⟨areaIndex (0,1,8),true,(46049/250000)⟩, ⟨areaIndex (3,5,8),true,(24823/250000)⟩,
   ⟨areaIndex (3,4,8),true,(127547/1000000)⟩, ⟨areaIndex (3,4,7),true,(6709/31250)⟩, ⟨areaIndex (2,5,7),false,(383851/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(506339/1000000)⟩, ⟨areaIndex (4,5,7),false,(97713/250000)⟩, ⟨areaIndex (1,7,8),true,(137751/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 34,[11, 384],⟨areaIndex (1,5,9),true,(737601/1000000)⟩⟩, .regular ⟨.polynomial 56,[15, 385],⟨areaIndex (2,3,5),true,(706003/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 386],⟨areaIndex (2,5,9),true,(706003/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 42, 415],⟨areaIndex (0,1,3),true,(419893/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 425, 413],⟨areaIndex (0,1,4),true,(92549/250000)⟩⟩, .regular ⟨.polynomial 38,[8, 426, 405],⟨areaIndex (0,2,4),true,(91351/250000)⟩⟩,
   .regular ⟨.polynomial 39,[430, 427, 12],⟨areaIndex (0,3,4),true,(313547/1000000)⟩⟩, .regular ⟨.polynomial 40,[42, 408, 14],⟨areaIndex (2,3,4),true,(41751/100000)⟩⟩,
   .regular ⟨.polynomial 41,[408, 9, 394],⟨areaIndex (2,4,5),true,(352299/1000000)⟩⟩, .regular ⟨.polynomial 57,[410, 24, 26],⟨areaIndex (2,4,9),true,(44461/100000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 48, 394],⟨areaIndex (3,5,7),true,(66089/200000)⟩⟩, .regular ⟨.polynomial 58,[444, 11, 442, 428, 34],⟨areaIndex (1,2,5),true,(11239/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(11239/100000)⟩, ⟨areaIndex (3,5,7),true,(66089/200000)⟩, ⟨areaIndex (2,4,9),true,(44461/100000)⟩,
   ⟨areaIndex (2,4,5),true,(352299/1000000)⟩, ⟨areaIndex (2,3,4),true,(41751/100000)⟩, ⟨areaIndex (0,3,4),true,(313547/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(91351/250000)⟩, ⟨areaIndex (0,1,4),true,(92549/250000)⟩, ⟨areaIndex (0,1,3),true,(419893/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(706003/1000000)⟩, ⟨areaIndex (2,3,5),true,(706003/1000000)⟩, ⟨areaIndex (1,5,9),true,(737601/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 71,[0, 413, 427, 3, 20],⟨areaIndex (1,2,4),true,(22517/200000)⟩⟩, .regular ⟨.polynomial 60,[9, 407, 6, 423, 35],⟨areaIndex (0,3,9),true,(107931/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 408, 424, 409, 36],⟨areaIndex (3,5,9),true,(122229/1000000)⟩⟩, .regular ⟨.polynomial 3,[446, 12, 47, 3, 390],⟨areaIndex (0,2,5),true,(10099/100000)⟩⟩,
   .regular ⟨.polynomial 61,[391, 36, 4, 32, 13],⟨areaIndex (1,4,5),false,(747787/1000000)⟩⟩, .regular ⟨.polynomial 5,[29, 399, 16, 401, 26],⟨areaIndex (1,5,8),true,(183329/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[16, 400, 19, 3, 37],⟨areaIndex (3,5,8),true,(19951/200000)⟩⟩, .regular ⟨.polynomial 7,[60, 401, 16, 403, 28],⟨areaIndex (2,5,8),true,(166389/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 432, 407, 437, 421, 20, 42],⟨areaIndex (2,5,7),true,(40289/200000)⟩⟩, .regular ⟨.polynomial 48,[6, 436, 18, 433, 424, 33, 359],⟨areaIndex (1,7,9),true,(111637/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[411, 16, 440, 14, 8, 423, 43],⟨areaIndex (0,3,7),true,(127567/1000000)⟩⟩, .regular ⟨.polynomial 66,[12, 423, 407, 15, 4, 424, 43],⟨areaIndex (3,7,8),true,(70659/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(70659/500000)⟩, ⟨areaIndex (0,3,7),true,(127567/1000000)⟩, ⟨areaIndex (1,7,9),true,(111637/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(40289/200000)⟩, ⟨areaIndex (2,5,8),true,(166389/1000000)⟩, ⟨areaIndex (3,5,8),true,(19951/200000)⟩,
   ⟨areaIndex (1,5,8),true,(183329/1000000)⟩, ⟨areaIndex (1,4,5),false,(747787/1000000)⟩, ⟨areaIndex (0,2,5),true,(10099/100000)⟩,
   ⟨areaIndex (3,5,9),true,(122229/1000000)⟩, ⟨areaIndex (0,3,9),true,(107931/1000000)⟩, ⟨areaIndex (1,2,4),true,(22517/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 62,[408, 14, 406, 425, 48, 424, 44],⟨areaIndex (7,8,9),true,(18029/125000)⟩⟩, .regular ⟨.polynomial 50,[21, 426, 18, 440, 20, 60, 47],⟨areaIndex (0,2,7),true,(172263/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[443, 50, 438, 23, 441, 11, 401],⟨areaIndex (2,3,7),true,(110301/1000000)⟩⟩, .regular ⟨.polynomial 72,[14, 51, 428, 26, 442, 43, 46],⟨areaIndex (1,4,7),true,(68727/500000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 52, 423, 43, 19, 417, 366],⟨areaIndex (4,7,9),true,(50587/250000)⟩⟩, .regular ⟨.polynomial 52,[42, 447, 7],⟨areaIndex (0,1,9),true,(10147/25000)⟩⟩,
   .regular ⟨.polynomial 73,[454, 450, 11],⟨areaIndex (0,3,5),true,(57151/200000)⟩⟩, .regular ⟨.polynomial 18,[443, 3, 38],⟨areaIndex (1,3,4),true,(222571/500000)⟩⟩,
   .regular ⟨.polynomial 19,[441, 14, 418],⟨areaIndex (1,4,5),true,(369329/1000000)⟩⟩, .regular ⟨.polynomial 54,[44, 11, 8],⟨areaIndex (1,8,9),true,(19681/50000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 435, 41],⟨areaIndex (2,3,4),true,(417989/1000000)⟩⟩, .regular ⟨.polynomial 22,[435, 15, 421],⟨areaIndex (2,4,5),true,(352389/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(352389/1000000)⟩, ⟨areaIndex (2,3,4),true,(417989/1000000)⟩, ⟨areaIndex (1,8,9),true,(19681/50000)⟩,
   ⟨areaIndex (1,4,5),true,(369329/1000000)⟩, ⟨areaIndex (1,3,4),true,(222571/500000)⟩, ⟨areaIndex (0,3,5),true,(57151/200000)⟩,
   ⟨areaIndex (0,1,9),true,(10147/25000)⟩, ⟨areaIndex (4,7,9),true,(50587/250000)⟩, ⟨areaIndex (1,4,7),true,(68727/500000)⟩,
   ⟨areaIndex (2,3,7),true,(110301/1000000)⟩, ⟨areaIndex (0,2,7),true,(172263/1000000)⟩, ⟨areaIndex (7,8,9),true,(18029/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 23,[437, 51, 7],⟨areaIndex (2,4,9),true,(111469/250000)⟩⟩, .regular ⟨.polynomial 25,[51, 52, 12],⟨areaIndex (2,8,9),true,(400913/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[19, 14, 422],⟨areaIndex (3,5,7),true,(334073/1000000)⟩⟩, .regular ⟨.polynomial 63,[423, 421, 14],⟨areaIndex (5,7,9),true,(41279/125000)⟩⟩,
   .regular ⟨.polynomial 26,[33],⟨areaIndex (0,1,3),false,(686453/1000000)⟩⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (0,1,4),false,(277429/500000)⟩⟩,
   .regular ⟨.polynomial 27,[37],⟨areaIndex (1,3,4),false,(157451/250000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,9),false,(647611/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,5),false,(138531/250000)⟩⟩, .regular ⟨.polynomial 29,[61],⟨areaIndex (2,5,9),false,(86019/100000)⟩⟩,
   .regular ⟨.polynomial 29,[43],⟨areaIndex (4,5,9),false,(293997/1000000)⟩⟩, .support 64 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [7, 57] ⟨areaIndex (4,7,9),true,(102031/500000)⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(102031/500000)⟩, ⟨areaIndex (4,5,9),false,(293997/1000000)⟩, ⟨areaIndex (2,5,9),false,(86019/100000)⟩,
   ⟨areaIndex (2,4,5),false,(138531/250000)⟩, ⟨areaIndex (2,4,9),false,(647611/1000000)⟩, ⟨areaIndex (1,3,4),false,(157451/250000)⟩,
   ⟨areaIndex (0,1,4),false,(277429/500000)⟩, ⟨areaIndex (0,1,3),false,(686453/1000000)⟩, ⟨areaIndex (5,7,9),true,(41279/125000)⟩,
   ⟨areaIndex (3,5,7),true,(334073/1000000)⟩, ⟨areaIndex (2,8,9),true,(400913/1000000)⟩, ⟨areaIndex (2,4,9),true,(111469/250000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.support 30 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [435, 57] ⟨areaIndex (4,5,9),true,(140907/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 458, 470, 53, 8, 6],⟨areaIndex (1,3,8),false,(552591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[427, 11, 62, 462, 464, 453, 47],⟨areaIndex (2,7,9),true,(6023/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 27, 62, 463, 482, 20, 471],⟨areaIndex (0,5,7),true,(2821/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[35, 438, 34, 461, 467, 453, 31],⟨areaIndex (2,7,8),true,(53243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[9, 5, 2, 454, 486, 48, 23],⟨areaIndex (0,1,7),true,(202381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[10, 6, 3, 455, 42, 21, 53],⟨areaIndex (1,5,7),true,(261913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[11, 7, 4, 456, 57, 464, 21],⟨areaIndex (1,7,8),true,(1111/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[12, 8, 5, 457, 11, 9],⟨areaIndex (4,5,7),false,(387931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[13, 9, 6, 458, 11, 8],⟨areaIndex (5,7,9),false,(5039/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[12, 18, 7, 37, 12],⟨areaIndex (2,5,7),false,(379383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 19, 8, 38, 24, 454, 453],⟨areaIndex (3,4,7),true,(43553/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(43553/200000)⟩, ⟨areaIndex (2,5,7),false,(379383/1000000)⟩, ⟨areaIndex (5,7,9),false,(5039/10000)⟩,
   ⟨areaIndex (4,5,7),false,(387931/1000000)⟩, ⟨areaIndex (1,7,8),true,(1111/8000)⟩, ⟨areaIndex (1,5,7),true,(261913/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(202381/1000000)⟩, ⟨areaIndex (2,7,8),true,(53243/500000)⟩, ⟨areaIndex (0,5,7),true,(2821/20000)⟩,
   ⟨areaIndex (2,7,9),true,(6023/40000)⟩, ⟨areaIndex (1,3,8),false,(552591/1000000)⟩, ⟨areaIndex (4,5,9),true,(140907/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[14, 442, 22, 40, 25, 455, 454],⟨areaIndex (3,4,8),true,(16017/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 443, 23, 41, 59, 46],⟨areaIndex (3,5,8),true,(99973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 446, 447, 448, 57, 493, 8],⟨areaIndex (0,1,8),true,(7427/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 447, 448, 449, 57, 47, 37],⟨areaIndex (0,2,8),true,(36293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[7, 448, 449, 450, 51, 52, 479],⟨areaIndex (1,2,8),true,(102343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 40, 447, 449, 44, 62],⟨areaIndex (2,5,8),true,(83739/500000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 450],⟨areaIndex (1,3,5),true,(29549/40000)⟩⟩, .regular ⟨.polynomial 34,[11, 451],⟨areaIndex (1,5,9),true,(29549/40000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 452],⟨areaIndex (2,3,5),true,(22073/31250)⟩⟩, .regular ⟨.polynomial 35,[16, 453],⟨areaIndex (2,5,9),true,(22073/31250)⟩⟩,
   .regular ⟨.polynomial 36,[16, 47, 482],⟨areaIndex (0,1,3),true,(105737/250000)⟩⟩, .regular ⟨.polynomial 37,[8, 492, 480],⟨areaIndex (0,1,4),true,(14867/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(14867/40000)⟩, ⟨areaIndex (0,1,3),true,(105737/250000)⟩, ⟨areaIndex (2,5,9),true,(22073/31250)⟩,
   ⟨areaIndex (2,3,5),true,(22073/31250)⟩, ⟨areaIndex (1,5,9),true,(29549/40000)⟩, ⟨areaIndex (1,3,5),true,(29549/40000)⟩,
   ⟨areaIndex (2,5,8),true,(83739/500000)⟩, ⟨areaIndex (1,2,8),true,(102343/1000000)⟩, ⟨areaIndex (0,2,8),true,(36293/200000)⟩,
   ⟨areaIndex (0,1,8),true,(7427/40000)⟩, ⟨areaIndex (3,5,8),true,(99973/1000000)⟩, ⟨areaIndex (3,4,8),true,(16017/125000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 38,[8, 493, 472],⟨areaIndex (0,2,4),true,(73493/200000)⟩⟩, .regular ⟨.polynomial 39,[497, 494, 12],⟨areaIndex (0,3,4),true,(39267/125000)⟩⟩,
   .regular ⟨.polynomial 40,[47, 475, 14],⟨areaIndex (2,3,4),true,(210533/500000)⟩⟩, .regular ⟨.polynomial 41,[475, 9, 461],⟨areaIndex (2,4,5),true,(176739/500000)⟩⟩,
   .regular ⟨.polynomial 57,[477, 25, 28],⟨areaIndex (2,4,9),true,(447637/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 53, 461],⟨areaIndex (3,5,7),true,(334291/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[511, 11, 509, 495, 37],⟨areaIndex (1,2,5),true,(112681/1000000)⟩⟩, .regular ⟨.polynomial 71,[0, 480, 494, 3, 20],⟨areaIndex (1,2,4),true,(114271/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 474, 6, 490, 37],⟨areaIndex (0,3,9),true,(108841/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 475, 491, 476, 38],⟨areaIndex (3,5,9),true,(1919/15625)⟩⟩,
   .regular ⟨.polynomial 61,[457, 37, 3, 33, 12],⟨areaIndex (1,4,5),false,(185509/250000)⟩⟩, .regular ⟨.polynomial 5,[28, 465, 15, 467, 25],⟨areaIndex (1,5,8),true,(92339/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(92339/500000)⟩, ⟨areaIndex (1,4,5),false,(185509/250000)⟩, ⟨areaIndex (3,5,9),true,(1919/15625)⟩,
   ⟨areaIndex (0,3,9),true,(108841/1000000)⟩, ⟨areaIndex (1,2,4),true,(114271/1000000)⟩, ⟨areaIndex (1,2,5),true,(112681/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(334291/1000000)⟩, ⟨areaIndex (2,4,9),true,(447637/1000000)⟩, ⟨areaIndex (2,4,5),true,(176739/500000)⟩,
   ⟨areaIndex (2,3,4),true,(210533/500000)⟩, ⟨areaIndex (0,3,4),true,(39267/125000)⟩, ⟨areaIndex (0,2,4),true,(73493/200000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 65,[15, 466, 18, 2, 38],⟨areaIndex (3,5,8),true,(50139/500000)⟩⟩, .regular ⟨.polynomial 7,[64, 467, 15, 469, 27],⟨areaIndex (2,5,8),true,(8377/50000)⟩⟩,
   .regular ⟨.polynomial 74,[500, 4, 18, 489, 40],⟨areaIndex (1,3,9),true,(46573/500000)⟩⟩, .regular ⟨.polynomial 8,[11, 499, 474, 504, 488, 20, 44],⟨areaIndex (2,5,7),true,(101239/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 503, 18, 500, 491, 33, 426],⟨areaIndex (1,7,9),true,(111873/1000000)⟩⟩, .regular ⟨.polynomial 49,[478, 16, 507, 14, 8, 490, 45],⟨areaIndex (0,3,7),true,(64433/500000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 490, 474, 15, 5, 491, 45],⟨areaIndex (3,7,8),true,(143603/1000000)⟩⟩, .regular ⟨.polynomial 62,[475, 14, 473, 492, 51, 491, 46],⟨areaIndex (7,8,9),true,(1827/12500)⟩⟩,
   .regular ⟨.polynomial 75,[20, 476, 501, 40, 513, 37, 35],⟨areaIndex (0,1,8),true,(92853/500000)⟩⟩, .regular ⟨.polynomial 67,[510, 53, 505, 23, 508, 11, 468],⟨areaIndex (2,3,7),true,(55321/500000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 54, 495, 26, 509, 45, 48],⟨areaIndex (1,4,7),true,(138971/1000000)⟩⟩, .regular ⟨.polynomial 76,[15, 477, 504, 25, 30, 46, 470],⟨areaIndex (2,4,8),true,(93109/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(93109/1000000)⟩, ⟨areaIndex (1,4,7),true,(138971/1000000)⟩, ⟨areaIndex (2,3,7),true,(55321/500000)⟩,
   ⟨areaIndex (0,1,8),true,(92853/500000)⟩, ⟨areaIndex (7,8,9),true,(1827/12500)⟩, ⟨areaIndex (3,7,8),true,(143603/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(64433/500000)⟩, ⟨areaIndex (1,7,9),true,(111873/1000000)⟩, ⟨areaIndex (2,5,7),true,(101239/500000)⟩,
   ⟨areaIndex (1,3,9),true,(46573/500000)⟩, ⟨areaIndex (2,5,8),true,(8377/50000)⟩, ⟨areaIndex (3,5,8),true,(50139/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 16,[21, 56, 491, 45, 20, 485, 434],⟨areaIndex (4,7,9),true,(20499/100000)⟩⟩, .regular ⟨.polynomial 77,[4, 518, 506],⟨areaIndex (0,1,4),true,(185853/500000)⟩⟩,
   .regular ⟨.polynomial 52,[44, 516, 9],⟨areaIndex (0,1,9),true,(203627/500000)⟩⟩, .regular ⟨.polynomial 73,[523, 519, 14],⟨areaIndex (0,3,5),true,(143139/500000)⟩⟩,
   .regular ⟨.polynomial 18,[512, 5, 40],⟨areaIndex (1,3,4),true,(56217/125000)⟩⟩, .regular ⟨.polynomial 19,[510, 17, 487],⟨areaIndex (1,4,5),true,(185339/500000)⟩⟩,
   .regular ⟨.polynomial 54,[46, 13, 10],⟨areaIndex (1,8,9),true,(99227/250000)⟩⟩, .regular ⟨.polynomial 20,[9, 504, 43],⟨areaIndex (2,3,4),true,(421407/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 18, 490],⟨areaIndex (2,4,5),true,(353649/1000000)⟩⟩, .regular ⟨.polynomial 23,[506, 54, 8],⟨areaIndex (2,4,9),true,(89713/200000)⟩⟩,
   .regular ⟨.polynomial 25,[53, 55, 14],⟨areaIndex (2,8,9),true,(403221/1000000)⟩⟩, .regular ⟨.polynomial 68,[22, 16, 491],⟨areaIndex (3,5,7),true,(336881/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(336881/1000000)⟩, ⟨areaIndex (2,8,9),true,(403221/1000000)⟩, ⟨areaIndex (2,4,9),true,(89713/200000)⟩,
   ⟨areaIndex (2,4,5),true,(353649/1000000)⟩, ⟨areaIndex (2,3,4),true,(421407/1000000)⟩, ⟨areaIndex (1,8,9),true,(99227/250000)⟩,
   ⟨areaIndex (1,4,5),true,(185339/500000)⟩, ⟨areaIndex (1,3,4),true,(56217/125000)⟩, ⟨areaIndex (0,3,5),true,(143139/500000)⟩,
   ⟨areaIndex (0,1,9),true,(203627/500000)⟩, ⟨areaIndex (0,1,4),true,(185853/500000)⟩, ⟨areaIndex (4,7,9),true,(20499/100000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 63,[492, 490, 16],⟨areaIndex (5,7,9),true,(1038/3125)⟩⟩, .regular ⟨.polynomial 26,[35],⟨areaIndex (0,1,3),false,(85733/125000)⟩⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (0,1,4),false,(68783/125000)⟩⟩, .regular ⟨.polynomial 27,[13],⟨areaIndex (1,3,4),false,(314147/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,9),false,(646351/1000000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,5),false,(110287/200000)⟩⟩,
   .regular ⟨.polynomial 29,[65],⟨areaIndex (2,5,9),false,(859093/1000000)⟩⟩, .regular ⟨.polynomial 29,[45],⟨areaIndex (4,5,9),false,(9177/31250)⟩⟩,
   .support 64 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [7, 59] ⟨areaIndex (4,7,9),true,(206201/1000000)⟩, .support 30 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [504, 59] ⟨areaIndex (4,5,9),true,(35393/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 527, 539, 25, 8, 6],⟨areaIndex (1,3,8),false,(275259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 528, 540, 26, 45, 18],⟨areaIndex (3,4,8),true,(129101/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(129101/1000000)⟩, ⟨areaIndex (1,3,8),false,(275259/500000)⟩, ⟨areaIndex (4,5,9),true,(35393/250000)⟩,
   ⟨areaIndex (4,7,9),true,(206201/1000000)⟩, ⟨areaIndex (4,5,9),false,(9177/31250)⟩, ⟨areaIndex (2,5,9),false,(859093/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(110287/200000)⟩, ⟨areaIndex (2,4,9),false,(646351/1000000)⟩, ⟨areaIndex (1,3,4),false,(314147/500000)⟩,
   ⟨areaIndex (0,1,4),false,(68783/125000)⟩, ⟨areaIndex (0,1,3),false,(85733/125000)⟩, ⟨areaIndex (5,7,9),true,(1038/3125)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[497, 12, 65, 532, 534, 523, 50],⟨areaIndex (2,7,9),true,(75303/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 30, 65, 533, 552, 21, 541],⟨areaIndex (0,5,7),true,(35439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[39, 508, 38, 531, 537, 523, 34],⟨areaIndex (2,7,8),true,(667/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[10, 6, 2, 524, 556, 25, 24],⟨areaIndex (0,1,7),true,(203157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[11, 7, 3, 525, 45, 22, 56],⟨areaIndex (1,5,7),true,(131437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[12, 8, 4, 526, 60, 534, 22],⟨areaIndex (1,7,8),true,(34927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[13, 9, 5, 527, 12, 10],⟨areaIndex (4,5,7),false,(385857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[14, 10, 6, 528, 12, 9],⟨areaIndex (5,7,9),false,(502319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[13, 19, 7, 40, 13],⟨areaIndex (2,5,7),false,(376327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[14, 20, 8, 41, 25, 524, 523],⟨areaIndex (3,4,7),true,(8799/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 512, 23, 44, 61, 48],⟨areaIndex (3,5,8),true,(20083/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 515, 516, 517, 33, 562, 7],⟨areaIndex (0,1,8),true,(46681/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(46681/250000)⟩, ⟨areaIndex (3,5,8),true,(20083/200000)⟩, ⟨areaIndex (3,4,7),true,(8799/40000)⟩,
   ⟨areaIndex (2,5,7),false,(376327/1000000)⟩, ⟨areaIndex (5,7,9),false,(502319/1000000)⟩, ⟨areaIndex (4,5,7),false,(385857/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(34927/250000)⟩, ⟨areaIndex (1,5,7),true,(131437/500000)⟩, ⟨areaIndex (0,1,7),true,(203157/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(667/6250)⟩, ⟨areaIndex (0,5,7),true,(35439/250000)⟩, ⟨areaIndex (2,7,9),true,(75303/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 516, 517, 518, 52, 53, 547],⟨areaIndex (1,2,8),true,(10287/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 41, 515, 517, 45, 63],⟨areaIndex (2,5,8),true,(168259/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 518],⟨areaIndex (1,3,5),true,(369779/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 519],⟨areaIndex (1,5,9),true,(369779/500000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 520],⟨areaIndex (2,3,5),true,(70657/100000)⟩⟩, .regular ⟨.polynomial 35,[14, 521],⟨areaIndex (2,5,9),true,(70657/100000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 48, 550],⟨areaIndex (0,1,3),true,(425023/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 560, 548],⟨areaIndex (0,1,4),true,(93181/250000)⟩⟩,
   .regular ⟨.polynomial 39,[564, 561, 20],⟨areaIndex (0,3,4),true,(315101/1000000)⟩⟩, .regular ⟨.polynomial 69,[553, 46, 11],⟨areaIndex (1,3,4),true,(225973/500000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 543, 12],⟨areaIndex (2,3,4),true,(423617/1000000)⟩⟩, .regular ⟨.polynomial 41,[47, 9, 529],⟨areaIndex (2,4,5),true,(5537/15625)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(5537/15625)⟩, ⟨areaIndex (2,3,4),true,(423617/1000000)⟩, ⟨areaIndex (1,3,4),true,(225973/500000)⟩,
   ⟨areaIndex (0,3,4),true,(315101/1000000)⟩, ⟨areaIndex (0,1,4),true,(93181/250000)⟩, ⟨areaIndex (0,1,3),true,(425023/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(70657/100000)⟩, ⟨areaIndex (2,3,5),true,(70657/100000)⟩, ⟨areaIndex (1,5,9),true,(369779/500000)⟩,
   ⟨areaIndex (1,3,5),true,(369779/500000)⟩, ⟨areaIndex (2,5,8),true,(168259/1000000)⟩, ⟨areaIndex (1,2,8),true,(10287/100000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 57,[545, 23, 27],⟨areaIndex (2,4,9),true,(449807/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 54, 529],⟨areaIndex (3,5,7),true,(168509/500000)⟩⟩,
   .regular ⟨.polynomial 58,[579, 11, 577, 563, 36],⟨areaIndex (1,2,5),true,(112891/1000000)⟩⟩, .regular ⟨.polynomial 71,[0, 548, 562, 3, 18],⟨areaIndex (1,2,4),true,(115471/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 542, 61, 543, 36],⟨areaIndex (3,5,9),true,(15407/125000)⟩⟩, .regular ⟨.polynomial 78,[8, 558, 570, 7, 38],⟨areaIndex (3,4,8),true,(64819/500000)⟩⟩,
   .regular ⟨.polynomial 5,[25, 532, 14, 534, 22],⟨areaIndex (1,5,8),true,(185591/1000000)⟩⟩, .regular ⟨.polynomial 65,[14, 533, 17, 2, 36],⟨areaIndex (3,5,8),true,(100629/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[64, 534, 14, 536, 24],⟨areaIndex (2,5,8),true,(84151/500000)⟩⟩, .regular ⟨.polynomial 74,[567, 4, 17, 556, 38],⟨areaIndex (1,3,9),true,(46701/500000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 566, 541, 571, 555, 19, 42],⟨areaIndex (2,5,7),true,(10161/50000)⟩⟩, .regular ⟨.polynomial 48,[6, 570, 17, 567, 558, 30, 493],⟨areaIndex (1,7,9),true,(2801/25000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(2801/25000)⟩, ⟨areaIndex (2,5,7),true,(10161/50000)⟩, ⟨areaIndex (1,3,9),true,(46701/500000)⟩,
   ⟨areaIndex (2,5,8),true,(84151/500000)⟩, ⟨areaIndex (3,5,8),true,(100629/1000000)⟩, ⟨areaIndex (1,5,8),true,(185591/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64819/500000)⟩, ⟨areaIndex (3,5,9),true,(15407/125000)⟩, ⟨areaIndex (1,2,4),true,(115471/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(112891/1000000)⟩, ⟨areaIndex (3,5,7),true,(168509/500000)⟩, ⟨areaIndex (2,4,9),true,(449807/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 66,[10, 60, 540, 13, 4, 557, 42],⟨areaIndex (3,7,8),true,(145319/1000000)⟩⟩, .regular ⟨.polynomial 62,[541, 12, 539, 558, 48, 61, 43],⟨areaIndex (7,8,9),true,(147629/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 559, 17, 573, 18, 64, 46],⟨areaIndex (0,2,7),true,(175189/1000000)⟩⟩, .regular ⟨.polynomial 75,[19, 543, 568, 37, 580, 34, 32],⟨areaIndex (0,1,8),true,(187359/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[577, 51, 572, 22, 575, 11, 535],⟨areaIndex (2,3,7),true,(11089/100000)⟩⟩, .regular ⟨.polynomial 72,[13, 52, 562, 25, 576, 43, 46],⟨areaIndex (1,4,7),true,(140031/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[14, 544, 571, 24, 29, 44, 537],⟨areaIndex (2,4,8),true,(93393/1000000)⟩⟩, .regular ⟨.polynomial 16,[20, 54, 558, 42, 19, 552, 501],⟨areaIndex (4,7,9),true,(103457/500000)⟩⟩,
   .regular ⟨.polynomial 77,[4, 585, 573],⟨areaIndex (0,1,4),true,(373359/1000000)⟩⟩, .regular ⟨.polynomial 52,[41, 583, 9],⟨areaIndex (0,1,9),true,(408197/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[590, 587, 16],⟨areaIndex (0,3,4),true,(157819/500000)⟩⟩, .regular ⟨.polynomial 73,[591, 587, 15],⟨areaIndex (0,3,5),true,(286629/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(286629/1000000)⟩, ⟨areaIndex (0,3,4),true,(157819/500000)⟩, ⟨areaIndex (0,1,9),true,(408197/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(373359/1000000)⟩, ⟨areaIndex (4,7,9),true,(103457/500000)⟩, ⟨areaIndex (2,4,8),true,(93393/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(140031/1000000)⟩, ⟨areaIndex (2,3,7),true,(11089/100000)⟩, ⟨areaIndex (0,1,8),true,(187359/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(175189/1000000)⟩, ⟨areaIndex (7,8,9),true,(147629/1000000)⟩, ⟨areaIndex (3,7,8),true,(145319/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 18,[580, 6, 38],⟨areaIndex (1,3,4),true,(226503/500000)⟩⟩, .regular ⟨.polynomial 19,[578, 18, 555],⟨areaIndex (1,4,5),true,(371591/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[44, 14, 12],⟨areaIndex (1,8,9),true,(399377/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 572, 41],⟨areaIndex (2,3,4),true,(84773/200000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 19, 558],⟨areaIndex (2,4,5),true,(70939/200000)⟩⟩, .regular ⟨.polynomial 23,[574, 52, 9],⟨areaIndex (2,4,9),true,(11263/25000)⟩⟩,
   .regular ⟨.polynomial 25,[51, 53, 16],⟨areaIndex (2,8,9),true,(80991/200000)⟩⟩, .regular ⟨.polynomial 68,[23, 18, 559],⟨areaIndex (3,5,7),true,(84737/250000)⟩⟩,
   .regular ⟨.polynomial 63,[560, 558, 18],⟨areaIndex (5,7,9),true,(333629/1000000)⟩⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (0,1,3),false,(342181/500000)⟩⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (0,1,4),false,(273497/500000)⟩⟩, .regular ⟨.polynomial 27,[14],⟨areaIndex (1,3,4),false,(626641/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(626641/1000000)⟩, ⟨areaIndex (0,1,4),false,(273497/500000)⟩, ⟨areaIndex (0,1,3),false,(342181/500000)⟩,
   ⟨areaIndex (5,7,9),true,(333629/1000000)⟩, ⟨areaIndex (3,5,7),true,(84737/250000)⟩, ⟨areaIndex (2,8,9),true,(80991/200000)⟩,
   ⟨areaIndex (2,4,9),true,(11263/25000)⟩, ⟨areaIndex (2,4,5),true,(70939/200000)⟩, ⟨areaIndex (2,3,4),true,(84773/200000)⟩,
   ⟨areaIndex (1,8,9),true,(399377/1000000)⟩, ⟨areaIndex (1,4,5),true,(371591/1000000)⟩, ⟨areaIndex (1,3,4),true,(226503/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,9),false,(129061/200000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,5),false,(13737/25000)⟩⟩,
   .regular ⟨.polynomial 29,[64],⟨areaIndex (2,5,9),false,(214607/250000)⟩⟩, .regular ⟨.polynomial 29,[45],⟨areaIndex (4,5,9),false,(29343/100000)⟩⟩,
   .support 64 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [7, 57] ⟨areaIndex (4,7,9),true,(20779/100000)⟩, .support 30 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [572, 57] ⟨areaIndex (4,5,9),true,(142003/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 595, 607, 26, 8, 6],⟨areaIndex (1,3,8),false,(137059/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 596, 608, 27, 28, 602, 588],⟨areaIndex (2,7,8),true,(106973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[565, 12, 63, 600, 602, 591, 50],⟨areaIndex (2,7,9),true,(37657/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 32, 63, 601, 620, 21, 609],⟨areaIndex (0,5,7),true,(71171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[9, 5, 1, 591, 623, 25, 24],⟨areaIndex (0,1,7),true,(203867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[10, 6, 2, 592, 44, 21, 55],⟨areaIndex (1,5,7),true,(263591/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(263591/1000000)⟩, ⟨areaIndex (0,1,7),true,(203867/1000000)⟩, ⟨areaIndex (0,5,7),true,(71171/500000)⟩,
   ⟨areaIndex (2,7,9),true,(37657/250000)⟩, ⟨areaIndex (2,7,8),true,(106973/1000000)⟩, ⟨areaIndex (1,3,8),false,(137059/250000)⟩,
   ⟨areaIndex (4,5,9),true,(142003/1000000)⟩, ⟨areaIndex (4,7,9),true,(20779/100000)⟩, ⟨areaIndex (4,5,9),false,(29343/100000)⟩,
   ⟨areaIndex (2,5,9),false,(214607/250000)⟩, ⟨areaIndex (2,4,5),false,(13737/25000)⟩, ⟨areaIndex (2,4,9),false,(129061/200000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[11, 7, 3, 593, 59, 601, 21],⟨areaIndex (1,7,8),true,(35083/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[12, 8, 4, 594, 11, 9],⟨areaIndex (4,5,7),false,(384319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[13, 9, 5, 595, 11, 8],⟨areaIndex (5,7,9),false,(62649/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[12, 18, 6, 40, 12],⟨areaIndex (2,5,7),false,(374171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 19, 7, 41, 24, 591, 590],⟨areaIndex (3,4,7),true,(221591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[14, 579, 22, 44, 60, 48],⟨areaIndex (3,5,8),true,(100713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 582, 583, 584, 33, 629, 7],⟨areaIndex (0,1,8),true,(187671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 583, 584, 585, 51, 52, 614],⟨areaIndex (1,2,8),true,(103251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 42, 582, 584, 45, 62],⟨areaIndex (2,5,8),true,(84409/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 585],⟨areaIndex (1,3,5),true,(370091/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 586],⟨areaIndex (1,5,9),true,(370091/500000)⟩⟩, .regular ⟨.polynomial 56,[15, 587],⟨areaIndex (2,3,5),true,(706823/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(706823/1000000)⟩, ⟨areaIndex (1,5,9),true,(370091/500000)⟩, ⟨areaIndex (1,3,5),true,(370091/500000)⟩,
   ⟨areaIndex (2,5,8),true,(84409/500000)⟩, ⟨areaIndex (1,2,8),true,(103251/1000000)⟩, ⟨areaIndex (0,1,8),true,(187671/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(100713/1000000)⟩, ⟨areaIndex (3,4,7),true,(221591/1000000)⟩, ⟨areaIndex (2,5,7),false,(374171/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(62649/125000)⟩, ⟨areaIndex (4,5,7),false,(384319/1000000)⟩, ⟨areaIndex (1,7,8),true,(35083/250000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 35,[16, 588],⟨areaIndex (2,5,9),true,(706823/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 626, 614],⟨areaIndex (0,1,4),true,(373671/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[44, 50, 21],⟨areaIndex (1,4,9),true,(459861/1000000)⟩⟩, .regular ⟨.polynomial 40,[46, 608, 10],⟨areaIndex (2,3,4),true,(425481/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[45, 7, 594],⟨areaIndex (2,4,5),true,(355211/1000000)⟩⟩, .regular ⟨.polynomial 57,[610, 20, 24],⟨areaIndex (2,4,9),true,(225709/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 53, 594],⟨areaIndex (3,5,7),true,(42379/125000)⟩⟩, .regular ⟨.polynomial 58,[644, 9, 642, 628, 33],⟨areaIndex (1,2,5),true,(113223/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 613, 627, 3, 16],⟨areaIndex (1,2,4),true,(116429/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 607, 59, 608, 33],⟨areaIndex (3,5,9),true,(1933/15625)⟩⟩,
   .regular ⟨.polynomial 5,[22, 596, 11, 598, 19],⟨areaIndex (1,5,8),true,(186257/1000000)⟩⟩, .regular ⟨.polynomial 65,[11, 597, 14, 1, 32],⟨areaIndex (3,5,8),true,(12613/125000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(12613/125000)⟩, ⟨areaIndex (1,5,8),true,(186257/1000000)⟩, ⟨areaIndex (3,5,9),true,(1933/15625)⟩,
   ⟨areaIndex (1,2,4),true,(116429/1000000)⟩, ⟨areaIndex (1,2,5),true,(113223/1000000)⟩, ⟨areaIndex (3,5,7),true,(42379/125000)⟩,
   ⟨areaIndex (2,4,9),true,(225709/500000)⟩, ⟨areaIndex (2,4,5),true,(355211/1000000)⟩, ⟨areaIndex (2,3,4),true,(425481/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(459861/1000000)⟩, ⟨areaIndex (0,1,4),true,(373671/1000000)⟩, ⟨areaIndex (2,5,9),true,(706823/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 7,[61, 598, 11, 600, 21],⟨areaIndex (2,5,8),true,(33773/200000)⟩⟩, .regular ⟨.polynomial 74,[631, 3, 14, 620, 34],⟨areaIndex (1,3,9),true,(11699/125000)⟩⟩,
   .regular ⟨.polynomial 81,[612, 19, 11, 642, 0, 639, 38],⟨areaIndex (0,8,9),true,(10999/100000)⟩⟩, .regular ⟨.polynomial 8,[10, 631, 606, 636, 620, 17, 39],⟨areaIndex (2,5,7),true,(101987/500000)⟩⟩,
   .regular ⟨.polynomial 66,[9, 57, 604, 12, 4, 621, 38],⟨areaIndex (3,7,8),true,(29343/200000)⟩⟩, .regular ⟨.polynomial 62,[605, 11, 603, 622, 44, 58, 39],⟨areaIndex (7,8,9),true,(9303/62500)⟩⟩,
   .regular ⟨.polynomial 75,[16, 606, 631, 32, 643, 30, 28],⟨areaIndex (0,1,8),true,(188653/1000000)⟩⟩, .regular ⟨.polynomial 67,[640, 46, 635, 18, 638, 9, 598],⟨areaIndex (2,3,7),true,(55549/500000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 47, 625, 21, 639, 38, 41],⟨areaIndex (1,4,7),true,(17603/125000)⟩⟩, .regular ⟨.polynomial 76,[12, 607, 634, 20, 25, 39, 600],⟨areaIndex (2,4,8),true,(93609/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 49, 621, 37, 17, 615, 564],⟨areaIndex (4,7,9),true,(104187/500000)⟩⟩, .regular ⟨.polynomial 77,[4, 648, 636],⟨areaIndex (0,1,4),true,(374653/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(374653/1000000)⟩, ⟨areaIndex (4,7,9),true,(104187/500000)⟩, ⟨areaIndex (2,4,8),true,(93609/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(17603/125000)⟩, ⟨areaIndex (2,3,7),true,(55549/500000)⟩, ⟨areaIndex (0,1,8),true,(188653/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(9303/62500)⟩, ⟨areaIndex (3,7,8),true,(29343/200000)⟩, ⟨areaIndex (2,5,7),true,(101987/500000)⟩,
   ⟨areaIndex (0,8,9),true,(10999/100000)⟩, ⟨areaIndex (1,3,9),true,(11699/125000)⟩, ⟨areaIndex (2,5,8),true,(33773/200000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 53,[648, 9, 610],⟨areaIndex (0,5,9),true,(29599/100000)⟩⟩, .regular ⟨.polynomial 19,[638, 14, 615],⟨areaIndex (1,4,5),true,(372257/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 631, 33],⟨areaIndex (2,3,4),true,(425689/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 14, 617],⟨areaIndex (2,4,5),true,(177737/500000)⟩⟩,
   .regular ⟨.polynomial 23,[633, 43, 5],⟨areaIndex (2,4,9),true,(226001/500000)⟩⟩, .regular ⟨.polynomial 25,[45, 44, 11],⟨areaIndex (2,8,9),true,(406449/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[18, 13, 618],⟨areaIndex (3,5,7),true,(340619/1000000)⟩⟩, .regular ⟨.polynomial 63,[619, 617, 13],⟨areaIndex (5,7,9),true,(5232/15625)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,3,4),false,(625347/1000000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,9),false,(322263/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,5),false,(273999/500000)⟩⟩, .regular ⟨.polynomial 29,[53],⟨areaIndex (2,5,9),false,(857997/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(857997/1000000)⟩, ⟨areaIndex (2,4,5),false,(273999/500000)⟩, ⟨areaIndex (2,4,9),false,(322263/500000)⟩,
   ⟨areaIndex (1,3,4),false,(625347/1000000)⟩, ⟨areaIndex (5,7,9),true,(5232/15625)⟩, ⟨areaIndex (3,5,7),true,(340619/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(406449/1000000)⟩, ⟨areaIndex (2,4,9),true,(226001/500000)⟩, ⟨areaIndex (2,4,5),true,(177737/500000)⟩,
   ⟨areaIndex (2,3,4),true,(425689/1000000)⟩, ⟨areaIndex (1,4,5),true,(372257/1000000)⟩, ⟨areaIndex (0,5,9),true,(29599/100000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 29,[35],⟨areaIndex (4,5,9),false,(293177/1000000)⟩⟩, .support 64 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [5, 47] ⟨areaIndex (4,7,9),true,(52263/250000)⟩,
   .support 30 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [629, 47] ⟨areaIndex (4,5,9),true,(142311/1000000)⟩, .regular ⟨.polynomial 31,[39],⟨areaIndex (3,4,5),false,(293177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[7, 47, 19, 656, 7],⟨areaIndex (3,4,7),false,(391523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[622, 10, 53, 657, 659, 648, 40],⟨areaIndex (2,7,9),true,(37663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 4, 0, 647, 34, 16, 43],⟨areaIndex (1,5,7),true,(52847/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[9, 5, 1, 648, 8, 6],⟨areaIndex (4,5,7),false,(19157/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[10, 6, 2, 649, 8, 5],⟨areaIndex (5,7,9),false,(500383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[9, 631, 15, 32, 45, 35],⟨areaIndex (3,5,8),true,(50481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 634, 635, 636, 6, 5],⟨areaIndex (3,4,8),false,(272617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[2, 29, 633, 635, 4, 48],⟨areaIndex (1,5,8),true,(93339/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(93339/500000)⟩, ⟨areaIndex (3,4,8),false,(272617/1000000)⟩, ⟨areaIndex (3,5,8),true,(50481/500000)⟩,
   ⟨areaIndex (5,7,9),false,(500383/1000000)⟩, ⟨areaIndex (4,5,7),false,(19157/50000)⟩, ⟨areaIndex (1,5,7),true,(52847/200000)⟩,
   ⟨areaIndex (2,7,9),true,(37663/250000)⟩, ⟨areaIndex (3,4,7),false,(391523/1000000)⟩, ⟨areaIndex (3,4,5),false,(293177/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(142311/1000000)⟩, ⟨areaIndex (4,7,9),true,(52263/250000)⟩, ⟨areaIndex (4,5,9),false,(293177/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(29599/100000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(372257/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93339/500000)⟩, ⟨areaIndex (1,5,9),true,(370091/500000)⟩,
   ⟨areaIndex (2,3,4),true,(425689/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(273999/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93609/1000000)⟩, ⟨areaIndex (2,5,7),true,(101987/500000)⟩,
   ⟨areaIndex (2,5,9),true,(706823/1000000)⟩, ⟨areaIndex (3,4,8),false,(272617/1000000)⟩, ⟨areaIndex (3,5,8),true,(50481/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(5232/15625)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hsub : exported.all (state51.contains) = true := by decide +kernel
  intro e he
  exact hb52 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpppppStage0
