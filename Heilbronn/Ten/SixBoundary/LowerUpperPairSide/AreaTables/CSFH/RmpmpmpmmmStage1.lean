module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(277227/500000)), ((21139/200000),(490167/1000000)), ((99421/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(35731/62500)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((88113/200000),(907/1000)), ((46701/250000),(11743/15625)), ((39739/200000),(630859/1000000)), ((101793/200000),(907/1000)), ((159939/200000),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(23541104031/31250000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(2339689/3125000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(267685540083/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(19170768357/200000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (23541104031/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (2339689/3125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (267685540083/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (19170768357/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 4 7 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 0 2 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 7 0 1 4 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 1 2 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 1 4 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 8 0 4 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 8 0 1 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 1 3 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 8 9 1 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,4,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[(0,1,3),(1,3,8)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,4,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,8,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 4 2 3 5 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 8 1 2 4 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 4 0 1 3 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 7 0 1 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (3,4,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (0,3,4) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 7 1 2 4 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 4 0 3 5 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 4 1 3 7 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 3 7 1 2 4 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 5 8 0 1 3 4

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 8 0 2 3 4

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (2,3,4,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,3,5) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,3,5,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,4,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 3 1 4 7 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 32, 19],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 33, 12],⟨areaIndex (1,8,9),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 18, 15],⟨areaIndex (3,4,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 3,[55, 47, 54, 50, 12],⟨areaIndex (0,5,9),true,(68603/500000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 35, 57, 42, 10],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 5,[45, 39, 43, 42, 8],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 37, 40, 39, 11],⟨areaIndex (1,7,9),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 31, 39, 37, 13],⟨areaIndex (3,4,8),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 31, 39, 32, 14],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 22, 35, 25, 10],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 33, 54, 48, 13],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩, .regular ⟨.polynomial 11,[49, 29, 42, 38, 13],⟨areaIndex (1,3,9),true,(97757/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(97757/1000000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩,
   ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (3,4,8),true,(116627/1000000)⟩, ⟨areaIndex (1,7,9),true,(101183/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (0,5,9),true,(68603/500000)⟩,
   ⟨areaIndex (3,4,8),false,(79607/200000)⟩, ⟨areaIndex (1,8,9),false,(141661/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[24, 0, 22, 49, 3, 47, 11],⟨areaIndex (4,7,9),true,(11927/100000)⟩⟩, .regular ⟨.polynomial 13,[33, 66, 54, 53, 2, 45, 16],⟨areaIndex (0,2,8),true,(130629/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 35, 58, 53, 9, 39, 17],⟨areaIndex (0,2,7),true,(93129/1000000)⟩⟩, .regular ⟨.polynomial 15,[55, 31, 39, 51, 47, 44, 16],⟨areaIndex (1,2,8),true,(176901/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 32, 28, 52, 48, 33, 17],⟨areaIndex (1,7,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 17,[64, 31, 13, 9, 61, 33, 17],⟨areaIndex (0,3,8),true,(74/625)⟩⟩,
   .regular ⟨.polynomial 18,[72, 30, 53, 63, 67, 50, 15],⟨areaIndex (0,1,7),true,(54323/500000)⟩⟩, .regular ⟨.polynomial 19,[56, 29, 37, 2, 7, 31, 22],⟨areaIndex (3,7,8),true,(11923/125000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 30, 53, 34, 55, 11, 18],⟨areaIndex (3,4,7),true,(143067/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 70, 56],⟨areaIndex (0,1,3),true,(147323/500000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 71, 50],⟨areaIndex (0,2,3),true,(279129/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 68, 47],⟨areaIndex (0,2,4),true,(316629/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(316629/1000000)⟩, ⟨areaIndex (0,2,3),true,(279129/1000000)⟩, ⟨areaIndex (0,1,3),true,(147323/500000)⟩,
   ⟨areaIndex (3,4,7),true,(143067/1000000)⟩, ⟨areaIndex (3,7,8),true,(11923/125000)⟩, ⟨areaIndex (0,1,7),true,(54323/500000)⟩,
   ⟨areaIndex (0,3,8),true,(74/625)⟩, ⟨areaIndex (1,7,8),true,(125473/1000000)⟩, ⟨areaIndex (1,2,8),true,(176901/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(93129/1000000)⟩, ⟨areaIndex (0,2,8),true,(130629/1000000)⟩, ⟨areaIndex (4,7,9),true,(11927/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6, 69, 16],⟨areaIndex (0,3,4),true,(328027/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 57, 49],⟨areaIndex (1,2,4),true,(362901/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 58, 18],⟨areaIndex (1,3,8),false,(342339/500000)⟩⟩, .regular ⟨.polynomial 27,[59, 10, 39],⟨areaIndex (1,4,7),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 21, 38],⟨areaIndex (1,8,9),true,(39957/125000)⟩⟩, .regular ⟨.polynomial 29,[57, 51, 9],⟨areaIndex (2,3,8),true,(35173/125000)⟩⟩,
   .regular ⟨.polynomial 30,[54, 20, 43],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (0,1,3),false,(671973/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (0,3,4),false,(352677/500000)⟩⟩, .regular ⟨.polynomial 32,[70],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .support 33 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [12, 7] ⟨areaIndex (0,1,8),true,(24361/250000)⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(87917/125000)⟩, ⟨areaIndex (0,1,8),true,(24361/250000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,3,4),false,(352677/500000)⟩, ⟨areaIndex (0,1,3),false,(671973/1000000)⟩, ⟨areaIndex (2,4,5),true,(37083/125000)⟩,
   ⟨areaIndex (2,3,8),true,(35173/125000)⟩, ⟨areaIndex (1,8,9),true,(39957/125000)⟩, ⟨areaIndex (1,4,7),true,(311473/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(342339/500000)⟩, ⟨areaIndex (1,2,4),true,(362901/1000000)⟩, ⟨areaIndex (0,3,4),true,(328027/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 71, 85, 17, 2, 3],⟨areaIndex (0,4,7),false,(110493/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[5, 72, 86, 18, 90, 42],⟨areaIndex (1,4,7),false,(632137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[1, 50, 81, 83, 86, 56, 53],⟨areaIndex (3,8,9),true,(12431/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[2, 51, 82, 84, 83, 26],⟨areaIndex (4,8,9),true,(68451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[48, 27, 82, 86, 95, 14, 78],⟨areaIndex (1,2,7),true,(121519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[49, 1, 82, 86, 96, 15, 79],⟨areaIndex (1,2,8),true,(178557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[48, 66, 74, 0, 36, 47],⟨areaIndex (1,3,8),false,(166947/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[49, 67, 75, 1, 50, 7],⟨areaIndex (2,3,8),false,(617913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[49, 23, 16, 79, 32, 75],⟨areaIndex (1,7,9),true,(106217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 25, 28, 80, 83, 72, 65],⟨areaIndex (2,7,9),true,(118903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[8, 58, 29, 78, 83, 25],⟨areaIndex (3,4,8),true,(123149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[50, 34, 2, 19, 99, 94, 43],⟨areaIndex (0,5,7),true,(27099/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(27099/250000)⟩, ⟨areaIndex (3,4,8),true,(123149/1000000)⟩, ⟨areaIndex (2,7,9),true,(118903/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(106217/1000000)⟩, ⟨areaIndex (2,3,8),false,(617913/1000000)⟩, ⟨areaIndex (1,3,8),false,(166947/250000)⟩,
   ⟨areaIndex (1,2,8),true,(178557/1000000)⟩, ⟨areaIndex (1,2,7),true,(121519/1000000)⟩, ⟨areaIndex (4,8,9),true,(68451/500000)⟩,
   ⟨areaIndex (3,8,9),true,(12431/100000)⟩, ⟨areaIndex (1,4,7),false,(632137/1000000)⟩, ⟨areaIndex (0,4,7),false,(110493/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[51, 8, 19, 80, 53, 36],⟨areaIndex (1,3,8),false,(327119/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[52, 9, 20, 81, 52],⟨areaIndex (1,8,9),false,(664403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 60, 5, 33, 87, 3, 68],⟨areaIndex (3,4,7),true,(36389/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 31, 73, 79, 106, 29, 16],⟨areaIndex (0,1,7),true,(124017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[53, 65, 68, 5, 30, 105, 104],⟨areaIndex (0,1,8),true,(127131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[54, 66, 69, 6, 30, 29, 103],⟨areaIndex (0,2,8),true,(19781/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[55, 67, 70, 7, 103, 100, 6],⟨areaIndex (0,7,8),true,(15733/125000)⟩⟩, .regular ⟨.polynomial 35,[35, 67],⟨areaIndex (1,3,4),true,(347617/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 105, 91],⟨areaIndex (0,1,3),true,(310017/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 102, 81],⟨areaIndex (0,2,4),true,(43031/125000)⟩⟩,
   .regular ⟨.polynomial 38,[103, 3, 70],⟨areaIndex (0,4,7),true,(38983/125000)⟩⟩, .regular ⟨.polynomial 39,[4, 101, 69],⟨areaIndex (0,8,9),true,(38983/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(38983/125000)⟩, ⟨areaIndex (0,4,7),true,(38983/125000)⟩, ⟨areaIndex (0,2,4),true,(43031/125000)⟩,
   ⟨areaIndex (0,1,3),true,(310017/1000000)⟩, ⟨areaIndex (1,3,4),true,(347617/500000)⟩, ⟨areaIndex (0,7,8),true,(15733/125000)⟩,
   ⟨areaIndex (0,2,8),true,(19781/125000)⟩, ⟨areaIndex (0,1,8),true,(127131/1000000)⟩, ⟨areaIndex (0,1,7),true,(124017/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(36389/200000)⟩, ⟨areaIndex (1,8,9),false,(664403/1000000)⟩, ⟨areaIndex (1,3,8),false,(327119/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[18, 92, 84],⟨areaIndex (1,2,4),true,(364557/1000000)⟩⟩, .regular ⟨.polynomial 41,[66, 96, 10],⟨areaIndex (1,4,7),false,(3871/6250)⟩⟩,
   .regular ⟨.polynomial 42,[90, 87, 11],⟨areaIndex (2,3,4),true,(73589/200000)⟩⟩, .regular ⟨.polynomial 43,[88, 17, 50],⟨areaIndex (2,4,9),true,(331173/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[86, 18, 74],⟨areaIndex (2,8,9),true,(304903/1000000)⟩⟩, .regular ⟨.polynomial 2,[18, 81, 78],⟨areaIndex (3,4,5),true,(309149/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[121, 113, 118, 8, 32],⟨areaIndex (0,2,5),true,(132889/1000000)⟩⟩, .regular ⟨.polynomial 3,[119, 111, 62, 114, 33],⟨areaIndex (0,5,9),true,(240053/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 56, 106, 12, 71],⟨areaIndex (1,2,3),true,(28037/250000)⟩⟩, .regular ⟨.polynomial 46,[0, 87, 13, 96, 33],⟨areaIndex (1,3,9),true,(106757/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[123, 4, 117, 14, 37],⟨areaIndex (1,4,5),true,(13799/100000)⟩⟩, .regular ⟨.polynomial 48,[15, 83, 103, 20, 9],⟨areaIndex (3,4,8),true,(2058/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(2058/15625)⟩, ⟨areaIndex (1,4,5),true,(13799/100000)⟩, ⟨areaIndex (1,3,9),true,(106757/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(28037/250000)⟩, ⟨areaIndex (0,5,9),true,(240053/1000000)⟩, ⟨areaIndex (0,2,5),true,(132889/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(309149/1000000)⟩, ⟨areaIndex (2,8,9),true,(304903/1000000)⟩, ⟨areaIndex (2,4,9),true,(331173/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(73589/200000)⟩, ⟨areaIndex (1,4,7),false,(3871/6250)⟩, ⟨areaIndex (1,2,4),true,(364557/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[101, 117, 88, 14, 42, 119, 39],⟨areaIndex (2,5,8),true,(137333/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 13, 9, 20, 111, 118, 76],⟨areaIndex (0,2,8),true,(91939/500000)⟩⟩,
   .regular ⟨.polynomial 12,[86, 4, 84, 18, 34, 109, 25],⟨areaIndex (4,7,9),true,(133463/1000000)⟩⟩, .regular ⟨.polynomial 51,[18, 100, 110, 17, 124, 14, 39],⟨areaIndex (0,1,7),true,(26943/200000)⟩⟩,
   .regular ⟨.polynomial 14,[129, 30, 120, 35, 71, 101, 79],⟨areaIndex (0,2,7),true,(59161/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 93, 101, 113, 109, 106, 78],⟨areaIndex (1,2,8),true,(7621/40000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 94, 90, 114, 110, 95, 79],⟨areaIndex (1,7,8),true,(32661/250000)⟩⟩, .regular ⟨.polynomial 52,[8, 128, 126, 114, 131, 28, 45],⟨areaIndex (3,5,7),true,(125499/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[127, 41, 12, 8, 124, 96, 80],⟨areaIndex (0,3,8),true,(28599/200000)⟩⟩, .regular ⟨.polynomial 19,[25, 91, 99, 2, 11, 93, 84],⟨areaIndex (3,7,8),true,(19397/200000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 131, 117],⟨areaIndex (0,1,3),true,(64143/200000)⟩⟩, .regular ⟨.polynomial 22,[6, 132, 111],⟨areaIndex (0,2,3),true,(152161/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(152161/500000)⟩, ⟨areaIndex (0,1,3),true,(64143/200000)⟩, ⟨areaIndex (3,7,8),true,(19397/200000)⟩,
   ⟨areaIndex (0,3,8),true,(28599/200000)⟩, ⟨areaIndex (3,5,7),true,(125499/1000000)⟩, ⟨areaIndex (1,7,8),true,(32661/250000)⟩,
   ⟨areaIndex (1,2,8),true,(7621/40000)⟩, ⟨areaIndex (0,2,7),true,(59161/500000)⟩, ⟨areaIndex (0,1,7),true,(26943/200000)⟩,
   ⟨areaIndex (4,7,9),true,(133463/1000000)⟩, ⟨areaIndex (0,2,8),true,(91939/500000)⟩, ⟨areaIndex (2,5,8),true,(137333/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[10, 129, 108],⟨areaIndex (0,2,4),true,(184939/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 130, 13],⟨areaIndex (0,3,4),true,(367707/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 118, 110],⟨areaIndex (1,2,4),true,(15061/40000)⟩⟩, .regular ⟨.polynomial 27,[119, 8, 99],⟨areaIndex (1,4,7),true,(79161/250000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 43, 98],⟨areaIndex (1,8,9),true,(329861/1000000)⟩⟩, .regular ⟨.polynomial 30,[113, 16, 102],⟨areaIndex (2,4,5),true,(323333/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 106, 103],⟨areaIndex (3,4,5),true,(19857/62500)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (0,1,3),false,(632293/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (0,3,4),false,(135857/200000)⟩⟩, .regular ⟨.polynomial 32,[37],⟨areaIndex (0,1,4),false,(152383/500000)⟩⟩,
   .regular ⟨.polynomial 54,[3],⟨areaIndex (2,3,5),false,(42643/62500)⟩⟩, .regular ⟨.polynomial 34,[32],⟨areaIndex (2,4,5),false,(126411/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(126411/200000)⟩, ⟨areaIndex (2,3,5),false,(42643/62500)⟩, ⟨areaIndex (0,1,4),false,(152383/500000)⟩,
   ⟨areaIndex (0,3,4),false,(135857/200000)⟩, ⟨areaIndex (0,1,3),false,(632293/1000000)⟩, ⟨areaIndex (3,4,5),true,(19857/62500)⟩,
   ⟨areaIndex (2,4,5),true,(323333/1000000)⟩, ⟨areaIndex (1,8,9),true,(329861/1000000)⟩, ⟨areaIndex (1,4,7),true,(79161/250000)⟩,
   ⟨areaIndex (1,2,4),true,(15061/40000)⟩, ⟨areaIndex (0,3,4),true,(367707/1000000)⟩, ⟨areaIndex (0,2,4),true,(184939/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(676667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 132, 146, 21, 3, 4],⟨areaIndex (0,4,7),false,(8192/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 133, 147, 22, 151, 103],⟨areaIndex (1,4,7),false,(153921/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 111, 44, 144, 143, 24],⟨areaIndex (4,8,9),true,(73389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[108, 0, 40, 145, 155, 13, 138],⟨areaIndex (1,2,8),true,(193463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[106, 50, 13, 136, 31, 132],⟨areaIndex (1,7,9),true,(109969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[53, 20, 23, 137, 140, 129, 37],⟨areaIndex (2,7,9),true,(61561/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 115, 24, 135, 47, 52],⟨areaIndex (3,4,8),true,(132499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[107, 29, 2, 16, 156, 151, 36],⟨areaIndex (0,5,7),true,(72533/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[108, 5, 16, 137, 157, 152, 37],⟨areaIndex (0,5,8),true,(27073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[109, 6, 17, 138, 111, 36],⟨areaIndex (1,3,8),false,(321713/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[110, 7, 18, 139, 110],⟨areaIndex (1,8,9),false,(654527/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(654527/1000000)⟩, ⟨areaIndex (1,3,8),false,(321713/500000)⟩, ⟨areaIndex (0,5,8),true,(27073/250000)⟩,
   ⟨areaIndex (0,5,7),true,(72533/500000)⟩, ⟨areaIndex (3,4,8),true,(132499/1000000)⟩, ⟨areaIndex (2,7,9),true,(61561/500000)⟩,
   ⟨areaIndex (1,7,9),true,(109969/1000000)⟩, ⟨areaIndex (1,2,8),true,(193463/1000000)⟩, ⟨areaIndex (4,8,9),true,(73389/500000)⟩,
   ⟨areaIndex (1,4,7),false,(153921/250000)⟩, ⟨areaIndex (0,4,7),false,(8192/15625)⟩, ⟨areaIndex (2,3,4),false,(676667/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 118, 6, 29, 52, 4, 126],⟨areaIndex (3,4,7),true,(92603/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[110, 122, 125, 5, 26, 162, 161],⟨areaIndex (0,1,8),true,(65641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[111, 123, 126, 6, 26, 25, 43],⟨areaIndex (0,2,8),true,(49481/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[112, 124, 127, 7, 160, 52, 6],⟨areaIndex (0,7,8),true,(139663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[113, 125, 128, 8, 15, 17],⟨areaIndex (2,3,8),false,(143187/250000)⟩⟩, .regular ⟨.polynomial 35,[31, 125],⟨areaIndex (1,3,4),true,(139367/200000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 159, 138],⟨areaIndex (0,2,4),true,(95981/250000)⟩⟩, .regular ⟨.polynomial 55,[34, 160, 11],⟨areaIndex (0,3,4),true,(184247/500000)⟩⟩,
   .regular ⟨.polynomial 38,[161, 4, 128],⟨areaIndex (0,4,7),true,(325663/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 159, 127],⟨areaIndex (0,8,9),true,(325663/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 150, 142],⟨areaIndex (1,2,4),true,(379463/1000000)⟩⟩, .regular ⟨.polynomial 42,[147, 144, 10],⟨areaIndex (2,3,4),true,(185603/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(185603/500000)⟩, ⟨areaIndex (1,2,4),true,(379463/1000000)⟩, ⟨areaIndex (0,8,9),true,(325663/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(325663/1000000)⟩, ⟨areaIndex (0,3,4),true,(184247/500000)⟩, ⟨areaIndex (0,2,4),true,(95981/250000)⟩,
   ⟨areaIndex (1,3,4),true,(139367/200000)⟩, ⟨areaIndex (2,3,8),false,(143187/250000)⟩, ⟨areaIndex (0,7,8),true,(139663/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(49481/250000)⟩, ⟨areaIndex (0,1,8),true,(65641/500000)⟩, ⟨areaIndex (3,4,7),true,(92603/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[145, 17, 45],⟨areaIndex (2,4,9),true,(69917/200000)⟩⟩, .regular ⟨.polynomial 44,[143, 18, 131],⟨areaIndex (2,8,9),true,(154561/500000)⟩⟩,
   .regular ⟨.polynomial 2,[18, 138, 135],⟨areaIndex (3,4,5),true,(318499/1000000)⟩⟩, .regular ⟨.polynomial 45,[178, 170, 175, 8, 29],⟨areaIndex (0,2,5),true,(72767/500000)⟩⟩,
   .regular ⟨.polynomial 56,[41, 171, 176, 8, 30],⟨areaIndex (0,3,5),true,(210313/1000000)⟩⟩, .regular ⟨.polynomial 3,[177, 169, 120, 172, 31],⟨areaIndex (0,5,9),true,(9641/40000)⟩⟩,
   .regular ⟨.polynomial 57,[181, 55, 178, 7, 32],⟨areaIndex (1,2,5),true,(157901/1000000)⟩⟩, .regular ⟨.polynomial 58,[44, 56, 179, 13, 131],⟨areaIndex (0,1,4),true,(110143/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 58, 166, 14, 131],⟨areaIndex (1,2,3),true,(58881/500000)⟩⟩, .regular ⟨.polynomial 46,[0, 147, 15, 156, 32],⟨areaIndex (1,3,9),true,(27989/250000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 7, 177, 16, 37],⟨areaIndex (1,4,5),true,(29409/200000)⟩⟩, .regular ⟨.polynomial 48,[17, 143, 163, 22, 32],⟨areaIndex (3,4,8),true,(133233/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(133233/1000000)⟩, ⟨areaIndex (1,4,5),true,(29409/200000)⟩, ⟨areaIndex (1,3,9),true,(27989/250000)⟩,
   ⟨areaIndex (1,2,3),true,(58881/500000)⟩, ⟨areaIndex (0,1,4),true,(110143/1000000)⟩, ⟨areaIndex (1,2,5),true,(157901/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(9641/40000)⟩, ⟨areaIndex (0,3,5),true,(210313/1000000)⟩, ⟨areaIndex (0,2,5),true,(72767/500000)⟩,
   ⟨areaIndex (3,4,5),true,(318499/1000000)⟩, ⟨areaIndex (2,8,9),true,(154561/500000)⟩, ⟨areaIndex (2,4,9),true,(69917/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 59,[13, 174, 11, 56, 170, 15, 135],⟨areaIndex (0,2,7),true,(125987/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 15, 12, 23, 171, 178, 136],⟨areaIndex (0,2,8),true,(199171/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[146, 4, 144, 20, 34, 169, 27],⟨areaIndex (4,7,9),true,(34529/250000)⟩⟩, .regular ⟨.polynomial 51,[52, 160, 170, 20, 184, 16, 38],⟨areaIndex (0,1,7),true,(148997/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 160, 152, 21, 30, 16, 40],⟨areaIndex (0,3,8),true,(30207/200000)⟩⟩, .regular ⟨.polynomial 61,[172, 16, 152, 18, 7, 162, 40],⟨areaIndex (1,7,9),true,(57793/500000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 154, 150, 174, 170, 58, 139],⟨areaIndex (1,7,8),true,(68321/500000)⟩⟩, .regular ⟨.polynomial 52,[8, 188, 186, 174, 191, 30, 45],⟨areaIndex (3,5,7),true,(64883/500000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 155, 19, 175, 178, 31, 143],⟨areaIndex (2,3,7),true,(47537/500000)⟩⟩, .regular ⟨.polynomial 63,[58, 154, 27, 35, 13, 157, 48],⟨areaIndex (1,5,8),true,(85039/500000)⟩⟩,
   .regular ⟨.polynomial 64,[58, 155, 22, 36, 27, 158, 49],⟨areaIndex (2,5,8),true,(38351/250000)⟩⟩, .regular ⟨.polynomial 19,[29, 153, 161, 4, 13, 155, 146],⟨areaIndex (3,7,8),true,(24579/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24579/250000)⟩, ⟨areaIndex (2,5,8),true,(38351/250000)⟩, ⟨areaIndex (1,5,8),true,(85039/500000)⟩,
   ⟨areaIndex (2,3,7),true,(47537/500000)⟩, ⟨areaIndex (3,5,7),true,(64883/500000)⟩, ⟨areaIndex (1,7,8),true,(68321/500000)⟩,
   ⟨areaIndex (1,7,9),true,(57793/500000)⟩, ⟨areaIndex (0,3,8),true,(30207/200000)⟩, ⟨areaIndex (0,1,7),true,(148997/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(34529/250000)⟩, ⟨areaIndex (0,2,8),true,(199171/1000000)⟩, ⟨areaIndex (0,2,7),true,(125987/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[8, 193, 179],⟨areaIndex (0,1,3),true,(334997/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 194, 4],⟨areaIndex (0,2,3),true,(314061/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 191, 170],⟨areaIndex (0,2,4),true,(385171/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 192, 15],⟨areaIndex (0,3,4),true,(94317/250000)⟩⟩,
   .regular ⟨.polynomial 27,[180, 9, 160],⟨areaIndex (1,4,7),true,(161321/500000)⟩⟩, .regular ⟨.polynomial 28,[10, 11, 159],⟨areaIndex (1,8,9),true,(86307/250000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 175, 41],⟨areaIndex (2,3,4),true,(2333/6250)⟩⟩, .regular ⟨.polynomial 30,[175, 8, 164],⟨areaIndex (2,4,5),true,(84851/250000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 168, 165],⟨areaIndex (3,4,5),true,(319233/1000000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (0,1,3),false,(155683/250000)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (0,3,4),false,(665003/1000000)⟩⟩, .regular ⟨.polynomial 32,[41],⟨areaIndex (0,1,4),false,(60633/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(60633/200000)⟩, ⟨areaIndex (0,3,4),false,(665003/1000000)⟩, ⟨areaIndex (0,1,3),false,(155683/250000)⟩,
   ⟨areaIndex (3,4,5),true,(319233/1000000)⟩, ⟨areaIndex (2,4,5),true,(84851/250000)⟩, ⟨areaIndex (2,3,4),true,(2333/6250)⟩,
   ⟨areaIndex (1,8,9),true,(86307/250000)⟩, ⟨areaIndex (1,4,7),true,(161321/500000)⟩, ⟨areaIndex (0,3,4),true,(94317/250000)⟩,
   ⟨areaIndex (0,2,4),true,(385171/1000000)⟩, ⟨areaIndex (0,2,3),true,(314061/1000000)⟩, ⟨areaIndex (0,1,3),true,(334997/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[28],⟨areaIndex (1,3,4),false,(889857/1000000)⟩⟩, .regular ⟨.polynomial 54,[4],⟨areaIndex (2,3,5),false,(680767/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (2,4,5),false,(3917/6250)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (2,3,4),false,(165149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 195, 209, 24, 4, 5],⟨areaIndex (0,4,7),false,(511653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 196, 210, 25, 33, 4],⟨areaIndex (1,4,7),false,(607623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 174, 50, 207, 206, 27],⟨areaIndex (4,8,9),true,(9453/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[171, 0, 45, 208, 218, 44, 201],⟨areaIndex (1,2,8),true,(39799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[57, 20, 25, 199, 202, 191, 42],⟨areaIndex (2,7,9),true,(62119/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 177, 26, 197, 51, 56],⟨areaIndex (3,4,8),true,(135001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[169, 31, 28, 17, 218, 213, 40],⟨areaIndex (0,5,7),true,(146403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[170, 4, 17, 199, 219, 214, 41],⟨areaIndex (0,5,8),true,(108393/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(108393/1000000)⟩, ⟨areaIndex (0,5,7),true,(146403/1000000)⟩, ⟨areaIndex (3,4,8),true,(135001/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(62119/500000)⟩, ⟨areaIndex (1,2,8),true,(39799/200000)⟩, ⟨areaIndex (4,8,9),true,(9453/62500)⟩,
   ⟨areaIndex (1,4,7),false,(607623/1000000)⟩, ⟨areaIndex (0,4,7),false,(511653/1000000)⟩, ⟨areaIndex (2,3,4),false,(165149/250000)⟩,
   ⟨areaIndex (2,4,5),false,(3917/6250)⟩, ⟨areaIndex (2,3,5),false,(680767/1000000)⟩, ⟨areaIndex (1,3,4),false,(889857/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[171, 5, 18, 200, 163, 176],⟨areaIndex (0,8,9),false,(155887/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[172, 6, 19, 201, 12, 39],⟨areaIndex (1,3,8),false,(317591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[173, 7, 20, 202, 173],⟨areaIndex (1,8,9),false,(650057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 181, 33, 32, 57, 5, 189],⟨areaIndex (3,4,7),true,(37371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[59, 28, 194, 31, 45, 208, 30],⟨areaIndex (1,5,7),true,(8073/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[174, 186, 189, 7, 27, 26, 49],⟨areaIndex (0,2,8),true,(6579/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[175, 187, 190, 8, 223, 57, 7],⟨areaIndex (0,7,8),true,(17799/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[176, 188, 191, 9, 15, 17],⟨areaIndex (2,3,8),false,(8893/15625)⟩⟩,
   .regular ⟨.polynomial 35,[32, 188],⟨areaIndex (1,3,4),true,(349083/500000)⟩⟩, .regular ⟨.polynomial 37,[3, 222, 201],⟨areaIndex (0,2,4),true,(24783/62500)⟩⟩,
   .regular ⟨.polynomial 55,[41, 223, 12],⟨areaIndex (0,3,4),true,(94759/250000)⟩⟩, .regular ⟨.polynomial 38,[224, 4, 191],⟨areaIndex (0,4,7),true,(41049/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(41049/125000)⟩, ⟨areaIndex (0,3,4),true,(94759/250000)⟩, ⟨areaIndex (0,2,4),true,(24783/62500)⟩,
   ⟨areaIndex (1,3,4),true,(349083/500000)⟩, ⟨areaIndex (2,3,8),false,(8893/15625)⟩, ⟨areaIndex (0,7,8),true,(17799/125000)⟩,
   ⟨areaIndex (0,2,8),true,(6579/31250)⟩, ⟨areaIndex (1,5,7),true,(8073/40000)⟩, ⟨areaIndex (3,4,7),true,(37371/200000)⟩,
   ⟨areaIndex (1,8,9),false,(650057/1000000)⟩, ⟨areaIndex (1,3,8),false,(317591/500000)⟩, ⟨areaIndex (0,8,9),false,(155887/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[5, 222, 190],⟨areaIndex (0,8,9),true,(41049/125000)⟩⟩, .regular ⟨.polynomial 39,[12, 6, 191],⟨areaIndex (0,7,9),false,(97039/250000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 214, 206],⟨areaIndex (1,2,4),true,(76999/200000)⟩⟩, .regular ⟨.polynomial 66,[218, 10, 43],⟨areaIndex (1,3,5),true,(424591/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[43, 209, 12],⟨areaIndex (2,3,4),true,(374929/1000000)⟩⟩, .regular ⟨.polynomial 43,[210, 20, 50],⟨areaIndex (2,4,9),true,(177677/500000)⟩⟩,
   .regular ⟨.polynomial 44,[208, 21, 196],⟨areaIndex (2,8,9),true,(155119/500000)⟩⟩, .regular ⟨.polynomial 2,[21, 203, 200],⟨areaIndex (3,4,5),true,(321001/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[243, 235, 240, 10, 32],⟨areaIndex (0,2,5),true,(150169/1000000)⟩⟩, .regular ⟨.polynomial 56,[44, 236, 241, 10, 33],⟨areaIndex (0,3,5),true,(219039/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[242, 234, 185, 237, 34],⟨areaIndex (0,5,9),true,(121149/500000)⟩⟩, .regular ⟨.polynomial 57,[246, 60, 243, 8, 35],⟨areaIndex (1,2,5),true,(16321/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(16321/100000)⟩, ⟨areaIndex (0,5,9),true,(121149/500000)⟩, ⟨areaIndex (0,3,5),true,(219039/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(150169/1000000)⟩, ⟨areaIndex (3,4,5),true,(321001/1000000)⟩, ⟨areaIndex (2,8,9),true,(155119/500000)⟩,
   ⟨areaIndex (2,4,9),true,(177677/500000)⟩, ⟨areaIndex (2,3,4),true,(374929/1000000)⟩, ⟨areaIndex (1,3,5),true,(424591/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(76999/200000)⟩, ⟨areaIndex (0,7,9),false,(97039/250000)⟩, ⟨areaIndex (0,8,9),true,(41049/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 58,[47, 61, 244, 15, 196],⟨areaIndex (0,1,4),true,(57661/500000)⟩⟩, .regular ⟨.polynomial 5,[10, 63, 231, 16, 196],⟨areaIndex (1,2,3),true,(120799/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 212, 17, 221, 34],⟨areaIndex (1,3,9),true,(23059/200000)⟩⟩, .regular ⟨.polynomial 47,[2, 7, 242, 18, 40],⟨areaIndex (1,4,5),true,(19163/125000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 208, 228, 24, 34],⟨areaIndex (3,4,8),true,(135457/1000000)⟩⟩, .regular ⟨.polynomial 59,[14, 239, 11, 61, 235, 17, 200],⟨areaIndex (0,2,7),true,(13339/100000)⟩⟩,
   .regular ⟨.polynomial 12,[210, 3, 208, 21, 35, 233, 28],⟨areaIndex (4,7,9),true,(141247/1000000)⟩⟩, .regular ⟨.polynomial 51,[54, 224, 234, 21, 248, 16, 39],⟨areaIndex (0,1,7),true,(31437/200000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 224, 216, 22, 32, 15, 41],⟨areaIndex (0,3,8),true,(15619/100000)⟩⟩, .regular ⟨.polynomial 61,[236, 15, 216, 18, 6, 226, 41],⟨areaIndex (1,7,9),true,(120459/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 218, 214, 18, 234, 62, 203],⟨areaIndex (1,7,8),true,(2793/20000)⟩⟩, .regular ⟨.polynomial 52,[7, 252, 250, 238, 255, 31, 47],⟨areaIndex (3,5,7),true,(132877/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(132877/1000000)⟩, ⟨areaIndex (1,7,8),true,(2793/20000)⟩, ⟨areaIndex (1,7,9),true,(120459/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(15619/100000)⟩, ⟨areaIndex (0,1,7),true,(31437/200000)⟩, ⟨areaIndex (4,7,9),true,(141247/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(13339/100000)⟩, ⟨areaIndex (3,4,8),true,(135457/1000000)⟩, ⟨areaIndex (1,4,5),true,(19163/125000)⟩,
   ⟨areaIndex (1,3,9),true,(23059/200000)⟩, ⟨areaIndex (1,2,3),true,(120799/1000000)⟩, ⟨areaIndex (0,1,4),true,(57661/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 62,[21, 219, 18, 239, 242, 32, 207],⟨areaIndex (2,3,7),true,(96421/1000000)⟩⟩, .regular ⟨.polynomial 63,[60, 218, 28, 37, 12, 221, 50],⟨areaIndex (1,5,8),true,(7071/40000)⟩⟩,
   .regular ⟨.polynomial 64,[60, 219, 21, 38, 28, 222, 51],⟨areaIndex (2,5,8),true,(160487/1000000)⟩⟩, .regular ⟨.polynomial 19,[30, 217, 225, 4, 12, 219, 210],⟨areaIndex (3,7,8),true,(19823/200000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 257, 243],⟨areaIndex (0,1,3),true,(68637/200000)⟩⟩, .regular ⟨.polynomial 22,[11, 258, 4],⟨areaIndex (0,2,3),true,(322811/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 255, 13],⟨areaIndex (0,3,4),true,(384647/1000000)⟩⟩, .regular ⟨.polynomial 67,[246, 38, 7],⟨areaIndex (1,3,5),true,(213851/500000)⟩⟩,
   .regular ⟨.polynomial 27,[244, 9, 224],⟨areaIndex (1,4,7),true,(6513/20000)⟩⟩, .regular ⟨.polynomial 28,[10, 11, 223],⟨areaIndex (1,8,9),true,(353109/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 239, 42],⟨areaIndex (2,3,4),true,(94069/250000)⟩⟩, .regular ⟨.polynomial 30,[239, 8, 228],⟨areaIndex (2,4,5),true,(346487/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(346487/1000000)⟩, ⟨areaIndex (2,3,4),true,(94069/250000)⟩, ⟨areaIndex (1,8,9),true,(353109/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(6513/20000)⟩, ⟨areaIndex (1,3,5),true,(213851/500000)⟩, ⟨areaIndex (0,3,4),true,(384647/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(322811/1000000)⟩, ⟨areaIndex (0,1,3),true,(68637/200000)⟩, ⟨areaIndex (3,7,8),true,(19823/200000)⟩,
   ⟨areaIndex (2,5,8),true,(160487/1000000)⟩, ⟨areaIndex (1,5,8),true,(7071/40000)⟩, ⟨areaIndex (2,3,7),true,(96421/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[19, 232, 229],⟨areaIndex (3,4,5),true,(321457/1000000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (0,1,3),false,(615353/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (0,3,4),false,(131363/200000)⟩⟩, .regular ⟨.polynomial 32,[42],⟨areaIndex (0,1,4),false,(150917/500000)⟩⟩,
   .regular ⟨.polynomial 32,[27],⟨areaIndex (1,3,4),false,(442339/500000)⟩⟩, .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 39] ⟨areaIndex (0,1,9),true,(12193/125000)⟩,
   .regular ⟨.polynomial 54,[5],⟨areaIndex (2,3,5),false,(678543/1000000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,4,5),false,(155931/250000)⟩⟩,
   .regular ⟨.polynomial 34,[8],⟨areaIndex (2,3,4),false,(653513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 260, 274, 25, 5, 6],⟨areaIndex (0,4,7),false,(5039/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 261, 275, 26, 33, 5],⟨areaIndex (1,4,7),false,(299921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 239, 52, 272, 271, 28],⟨areaIndex (4,8,9),true,(154153/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(154153/1000000)⟩, ⟨areaIndex (1,4,7),false,(299921/500000)⟩, ⟨areaIndex (0,4,7),false,(5039/10000)⟩,
   ⟨areaIndex (2,3,4),false,(653513/1000000)⟩, ⟨areaIndex (2,4,5),false,(155931/250000)⟩, ⟨areaIndex (2,3,5),false,(678543/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(12193/125000)⟩, ⟨areaIndex (1,3,4),false,(442339/500000)⟩, ⟨areaIndex (0,1,4),false,(150917/500000)⟩,
   ⟨areaIndex (0,3,4),false,(131363/200000)⟩, ⟨areaIndex (0,1,3),false,(615353/1000000)⟩, ⟨areaIndex (3,4,5),true,(321457/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[236, 0, 47, 273, 283, 45, 266],⟨areaIndex (1,2,8),true,(201947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[59, 21, 26, 264, 267, 256, 42],⟨areaIndex (2,7,9),true,(62403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 242, 27, 262, 53, 58],⟨areaIndex (3,4,8),true,(68607/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[234, 32, 29, 18, 283, 278, 40],⟨areaIndex (0,5,7),true,(29473/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[235, 4, 18, 264, 284, 279, 41],⟨areaIndex (0,5,8),true,(4341/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[236, 5, 19, 265, 11, 241],⟨areaIndex (0,8,9),false,(310043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[237, 6, 20, 266, 13, 39],⟨areaIndex (1,3,8),false,(157049/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[238, 7, 21, 267, 238],⟨areaIndex (1,8,9),false,(40447/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[0, 246, 34, 33, 14, 2],⟨areaIndex (0,7,9),false,(383149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 247, 35, 34, 60, 6, 255],⟨areaIndex (3,4,7),true,(47049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[62, 30, 260, 33, 46, 26, 32],⟨areaIndex (1,5,7),true,(104363/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[240, 252, 255, 8, 29, 61, 50],⟨areaIndex (0,2,8),true,(216889/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(216889/1000000)⟩, ⟨areaIndex (1,5,7),true,(104363/500000)⟩, ⟨areaIndex (3,4,7),true,(47049/250000)⟩,
   ⟨areaIndex (0,7,9),false,(383149/1000000)⟩, ⟨areaIndex (1,8,9),false,(40447/62500)⟩, ⟨areaIndex (1,3,8),false,(157049/250000)⟩,
   ⟨areaIndex (0,8,9),false,(310043/500000)⟩, ⟨areaIndex (0,5,8),true,(4341/40000)⟩, ⟨areaIndex (0,5,7),true,(29473/200000)⟩,
   ⟨areaIndex (3,4,8),true,(68607/500000)⟩, ⟨areaIndex (2,7,9),true,(62403/500000)⟩, ⟨areaIndex (1,2,8),true,(201947/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[241, 253, 256, 9, 289, 60, 8],⟨areaIndex (0,7,8),true,(28651/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[242, 254, 257, 10, 16, 18],⟨areaIndex (2,3,8),false,(566509/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[34, 254],⟨areaIndex (1,3,4),true,(139793/200000)⟩⟩, .regular ⟨.polynomial 37,[3, 288, 267],⟨areaIndex (0,2,4),true,(402889/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[43, 289, 13],⟨areaIndex (0,3,4),true,(96601/250000)⟩⟩, .regular ⟨.polynomial 38,[290, 4, 257],⟨areaIndex (0,4,7),true,(65851/200000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 288, 256],⟨areaIndex (0,8,9),true,(65851/200000)⟩⟩, .regular ⟨.polynomial 40,[18, 279, 271],⟨areaIndex (1,2,4),true,(387947/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[283, 9, 44],⟨areaIndex (1,3,5),true,(434603/1000000)⟩⟩, .regular ⟨.polynomial 42,[44, 274, 11],⟨areaIndex (2,3,4),true,(377617/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[275, 20, 51],⟨areaIndex (2,4,9),true,(359053/1000000)⟩⟩, .regular ⟨.polynomial 44,[273, 21, 261],⟨areaIndex (2,8,9),true,(155403/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(155403/500000)⟩, ⟨areaIndex (2,4,9),true,(359053/1000000)⟩, ⟨areaIndex (2,3,4),true,(377617/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(434603/1000000)⟩, ⟨areaIndex (1,2,4),true,(387947/1000000)⟩, ⟨areaIndex (0,8,9),true,(65851/200000)⟩,
   ⟨areaIndex (0,4,7),true,(65851/200000)⟩, ⟨areaIndex (0,3,4),true,(96601/250000)⟩, ⟨areaIndex (0,2,4),true,(402889/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(139793/200000)⟩, ⟨areaIndex (2,3,8),false,(566509/1000000)⟩, ⟨areaIndex (0,7,8),true,(28651/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 2,[21, 268, 265],⟨areaIndex (3,4,5),true,(161607/500000)⟩⟩, .regular ⟨.polynomial 45,[308, 300, 305, 9, 33],⟨areaIndex (0,2,5),true,(152791/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[45, 301, 306, 9, 34],⟨areaIndex (0,3,5),true,(112399/500000)⟩⟩, .regular ⟨.polynomial 69,[307, 9, 55, 302, 35],⟨areaIndex (0,5,7),true,(3747/25000)⟩⟩,
   .regular ⟨.polynomial 3,[308, 300, 34, 303, 36],⟨areaIndex (0,5,9),true,(243887/1000000)⟩⟩, .regular ⟨.polynomial 57,[312, 61, 309, 9, 37],⟨areaIndex (1,2,5),true,(10423/62500)⟩⟩,
   .regular ⟨.polynomial 58,[49, 62, 310, 15, 262],⟨areaIndex (0,1,4),true,(59391/500000)⟩⟩, .regular ⟨.polynomial 5,[11, 64, 297, 16, 262],⟨areaIndex (1,2,3),true,(1227/10000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 278, 17, 287, 35],⟨areaIndex (1,3,9),true,(116929/1000000)⟩⟩, .regular ⟨.polynomial 47,[2, 8, 308, 18, 42],⟨areaIndex (1,4,5),true,(157419/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 274, 294, 24, 35],⟨areaIndex (3,4,8),true,(68773/500000)⟩⟩, .regular ⟨.polynomial 59,[15, 305, 12, 63, 301, 17, 266],⟨areaIndex (0,2,7),true,(13769/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(13769/100000)⟩, ⟨areaIndex (3,4,8),true,(68773/500000)⟩, ⟨areaIndex (1,4,5),true,(157419/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(116929/1000000)⟩, ⟨areaIndex (1,2,3),true,(1227/10000)⟩, ⟨areaIndex (0,1,4),true,(59391/500000)⟩,
   ⟨areaIndex (1,2,5),true,(10423/62500)⟩, ⟨areaIndex (0,5,9),true,(243887/1000000)⟩, ⟨areaIndex (0,5,7),true,(3747/25000)⟩,
   ⟨areaIndex (0,3,5),true,(112399/500000)⟩, ⟨areaIndex (0,2,5),true,(152791/1000000)⟩, ⟨areaIndex (3,4,5),true,(161607/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 12,[276, 3, 274, 21, 36, 299, 29],⟨areaIndex (4,7,9),true,(17951/125000)⟩⟩, .regular ⟨.polynomial 51,[56, 290, 300, 21, 314, 17, 40],⟨areaIndex (0,1,7),true,(8069/50000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 290, 282, 22, 33, 16, 42],⟨areaIndex (0,3,8),true,(79647/500000)⟩⟩, .regular ⟨.polynomial 61,[302, 16, 282, 19, 6, 292, 42],⟨areaIndex (1,7,9),true,(122943/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 284, 280, 19, 300, 64, 269],⟨areaIndex (1,7,8),true,(142219/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 318, 316, 304, 321, 31, 49],⟨areaIndex (3,5,7),true,(16893/125000)⟩⟩,
   .regular ⟨.polynomial 62,[22, 285, 19, 305, 308, 32, 273],⟨areaIndex (2,3,7),true,(24313/250000)⟩⟩, .regular ⟨.polynomial 63,[62, 284, 28, 38, 12, 287, 52],⟨areaIndex (1,5,8),true,(1809/10000)⟩⟩,
   .regular ⟨.polynomial 64,[62, 285, 22, 39, 28, 288, 53],⟨areaIndex (2,5,8),true,(82573/500000)⟩⟩, .regular ⟨.polynomial 19,[30, 283, 291, 4, 12, 285, 276],⟨areaIndex (3,7,8),true,(19927/200000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 323, 309],⟨areaIndex (0,1,3),true,(17369/50000)⟩⟩, .regular ⟨.polynomial 22,[11, 324, 4],⟨areaIndex (0,2,3),true,(163971/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(163971/500000)⟩, ⟨areaIndex (0,1,3),true,(17369/50000)⟩, ⟨areaIndex (3,7,8),true,(19927/200000)⟩,
   ⟨areaIndex (2,5,8),true,(82573/500000)⟩, ⟨areaIndex (1,5,8),true,(1809/10000)⟩, ⟨areaIndex (2,3,7),true,(24313/250000)⟩,
   ⟨areaIndex (3,5,7),true,(16893/125000)⟩, ⟨areaIndex (1,7,8),true,(142219/1000000)⟩, ⟨areaIndex (1,7,9),true,(122943/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(79647/500000)⟩, ⟨areaIndex (0,1,7),true,(8069/50000)⟩, ⟨areaIndex (4,7,9),true,(17951/125000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[9, 321, 13],⟨areaIndex (0,3,4),true,(4873/12500)⟩⟩, .regular ⟨.polynomial 67,[312, 38, 7],⟨areaIndex (1,3,5),true,(43687/100000)⟩⟩,
   .regular ⟨.polynomial 27,[310, 9, 290],⟨areaIndex (1,4,7),true,(328219/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 11, 289],⟨areaIndex (1,8,9),true,(179081/500000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 305, 42],⟨areaIndex (2,3,4),true,(23653/62500)⟩⟩, .regular ⟨.polynomial 30,[305, 8, 294],⟨areaIndex (2,4,5),true,(175573/500000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 298, 295],⟨areaIndex (3,4,5),true,(161773/500000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (0,1,3),false,(7627/12500)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (0,3,4),false,(32631/50000)⟩⟩, .regular ⟨.polynomial 32,[42],⟨areaIndex (0,1,4),false,(60207/200000)⟩⟩,
   .regular ⟨.polynomial 32,[27],⟨areaIndex (1,3,4),false,(440609/500000)⟩⟩, .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 50] ⟨areaIndex (0,1,9),true,(100937/1000000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(100937/1000000)⟩, ⟨areaIndex (1,3,4),false,(440609/500000)⟩, ⟨areaIndex (0,1,4),false,(60207/200000)⟩,
   ⟨areaIndex (0,3,4),false,(32631/50000)⟩, ⟨areaIndex (0,1,3),false,(7627/12500)⟩, ⟨areaIndex (3,4,5),true,(161773/500000)⟩,
   ⟨areaIndex (2,4,5),true,(175573/500000)⟩, ⟨areaIndex (2,3,4),true,(23653/62500)⟩, ⟨areaIndex (1,8,9),true,(179081/500000)⟩,
   ⟨areaIndex (1,4,7),true,(328219/1000000)⟩, ⟨areaIndex (1,3,5),true,(43687/100000)⟩, ⟨areaIndex (0,3,4),true,(4873/12500)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 54,[5],⟨areaIndex (2,3,5),false,(338227/500000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,4,5),false,(38847/62500)⟩⟩,
   .regular ⟨.polynomial 34,[8],⟨areaIndex (2,3,4),false,(324427/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 326, 340, 25, 5, 6],⟨areaIndex (0,4,7),false,(499561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 327, 341, 26, 33, 5],⟨areaIndex (1,4,7),false,(118897/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 305, 52, 338, 337, 28],⟨areaIndex (4,8,9),true,(155931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[302, 0, 47, 339, 349, 46, 332],⟨areaIndex (1,2,8),true,(101669/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[60, 21, 26, 330, 333, 322, 43],⟨areaIndex (2,7,9),true,(31311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 308, 27, 328, 53, 58],⟨areaIndex (3,4,8),true,(27757/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[300, 3, 17, 329, 349, 344, 40],⟨areaIndex (0,5,8),true,(10869/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[301, 4, 18, 330, 10, 306],⟨areaIndex (0,8,9),false,(617551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[302, 5, 19, 331, 12, 38],⟨areaIndex (1,3,8),false,(623771/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(623771/1000000)⟩, ⟨areaIndex (0,8,9),false,(617551/1000000)⟩, ⟨areaIndex (0,5,8),true,(10869/100000)⟩,
   ⟨areaIndex (3,4,8),true,(27757/200000)⟩, ⟨areaIndex (2,7,9),true,(31311/250000)⟩, ⟨areaIndex (1,2,8),true,(101669/500000)⟩,
   ⟨areaIndex (4,8,9),true,(155931/1000000)⟩, ⟨areaIndex (1,4,7),false,(118897/200000)⟩, ⟨areaIndex (0,4,7),false,(499561/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(324427/500000)⟩, ⟨areaIndex (2,4,5),false,(38847/62500)⟩, ⟨areaIndex (2,3,5),false,(338227/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[303, 6, 20, 332, 303],⟨areaIndex (1,8,9),false,(322687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[0, 311, 33, 32, 13, 2],⟨areaIndex (0,7,9),false,(47241/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 312, 34, 33, 59, 5, 320],⟨areaIndex (3,4,7),true,(189043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[61, 29, 325, 32, 45, 25, 31],⟨areaIndex (1,5,7),true,(106767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[305, 317, 320, 7, 28, 60, 50],⟨areaIndex (0,2,8),true,(110253/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[306, 318, 321, 8, 354, 59, 49],⟨areaIndex (0,7,8),true,(144137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[307, 319, 322, 9, 15, 17],⟨areaIndex (2,3,8),false,(564343/1000000)⟩⟩, .regular ⟨.polynomial 35,[33, 319],⟨areaIndex (1,3,4),true,(139897/200000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 353, 332],⟨areaIndex (0,2,4),true,(203253/500000)⟩⟩, .regular ⟨.polynomial 55,[42, 354, 12],⟨areaIndex (0,3,4),true,(391079/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[355, 4, 322],⟨areaIndex (0,4,7),true,(330137/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 353, 321],⟨areaIndex (0,8,9),true,(330137/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(330137/1000000)⟩, ⟨areaIndex (0,4,7),true,(330137/1000000)⟩, ⟨areaIndex (0,3,4),true,(391079/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(203253/500000)⟩, ⟨areaIndex (1,3,4),true,(139897/200000)⟩, ⟨areaIndex (2,3,8),false,(564343/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(144137/1000000)⟩, ⟨areaIndex (0,2,8),true,(110253/500000)⟩, ⟨areaIndex (1,5,7),true,(106767/500000)⟩,
   ⟨areaIndex (3,4,7),true,(189043/1000000)⟩, ⟨areaIndex (0,7,9),false,(47241/125000)⟩, ⟨areaIndex (1,8,9),false,(322687/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 40,[17, 344, 336],⟨areaIndex (1,2,4),true,(194669/500000)⟩⟩, .regular ⟨.polynomial 66,[348, 9, 43],⟨areaIndex (1,3,5),true,(220839/500000)⟩⟩,
   .regular ⟨.polynomial 42,[43, 339, 11],⟨areaIndex (2,3,4),true,(75859/200000)⟩⟩, .regular ⟨.polynomial 43,[340, 19, 50],⟨areaIndex (2,4,9),true,(90463/250000)⟩⟩,
   .regular ⟨.polynomial 44,[338, 20, 326],⟨areaIndex (2,8,9),true,(77811/250000)⟩⟩, .regular ⟨.polynomial 2,[20, 333, 330],⟨areaIndex (3,4,5),true,(64957/200000)⟩⟩,
   .regular ⟨.polynomial 45,[373, 365, 370, 9, 32],⟨areaIndex (0,2,5),true,(77157/500000)⟩⟩, .regular ⟨.polynomial 56,[44, 366, 371, 9, 33],⟨areaIndex (0,3,5),true,(45627/200000)⟩⟩,
   .regular ⟨.polynomial 69,[372, 9, 54, 367, 34],⟨areaIndex (0,5,7),true,(75923/500000)⟩⟩, .regular ⟨.polynomial 3,[373, 365, 33, 368, 35],⟨areaIndex (0,5,9),true,(245583/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[377, 60, 374, 9, 36],⟨areaIndex (1,2,5),true,(168911/1000000)⟩⟩, .regular ⟨.polynomial 58,[48, 61, 375, 15, 327],⟨areaIndex (0,1,4),true,(30231/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(30231/250000)⟩, ⟨areaIndex (1,2,5),true,(168911/1000000)⟩, ⟨areaIndex (0,5,9),true,(245583/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(75923/500000)⟩, ⟨areaIndex (0,3,5),true,(45627/200000)⟩, ⟨areaIndex (0,2,5),true,(77157/500000)⟩,
   ⟨areaIndex (3,4,5),true,(64957/200000)⟩, ⟨areaIndex (2,8,9),true,(77811/250000)⟩, ⟨areaIndex (2,4,9),true,(90463/250000)⟩,
   ⟨areaIndex (2,3,4),true,(75859/200000)⟩, ⟨areaIndex (1,3,5),true,(220839/500000)⟩, ⟨areaIndex (1,2,4),true,(194669/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 5,[11, 63, 362, 16, 327],⟨areaIndex (1,2,3),true,(24729/200000)⟩⟩, .regular ⟨.polynomial 46,[0, 343, 17, 352, 34],⟨areaIndex (1,3,9),true,(58989/500000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 8, 373, 18, 41],⟨areaIndex (1,4,5),true,(159857/1000000)⟩⟩, .regular ⟨.polynomial 70,[3, 33, 371, 359, 330],⟨areaIndex (0,4,8),true,(46627/500000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 63, 372, 340, 36],⟨areaIndex (4,8,9),true,(31201/200000)⟩⟩, .regular ⟨.polynomial 48,[21, 341, 361, 26, 36],⟨areaIndex (3,4,8),true,(138999/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 372, 14, 64, 368, 19, 333],⟨areaIndex (0,2,7),true,(35029/250000)⟩⟩, .regular ⟨.polynomial 12,[343, 5, 341, 23, 2, 366, 31],⟨areaIndex (4,7,9),true,(145137/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[57, 357, 367, 23, 381, 19, 41],⟨areaIndex (0,1,7),true,(163857/1000000)⟩⟩, .regular ⟨.polynomial 60,[13, 357, 349, 24, 35, 18, 43],⟨areaIndex (0,3,8),true,(32257/200000)⟩⟩,
   .regular ⟨.polynomial 61,[369, 18, 349, 21, 8, 359, 43],⟨areaIndex (1,7,9),true,(124577/1000000)⟩⟩, .regular ⟨.polynomial 16,[56, 351, 347, 21, 367, 65, 336],⟨areaIndex (1,7,8),true,(36029/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(36029/250000)⟩, ⟨areaIndex (1,7,9),true,(124577/1000000)⟩, ⟨areaIndex (0,3,8),true,(32257/200000)⟩,
   ⟨areaIndex (0,1,7),true,(163857/1000000)⟩, ⟨areaIndex (4,7,9),true,(145137/1000000)⟩, ⟨areaIndex (0,2,7),true,(35029/250000)⟩,
   ⟨areaIndex (3,4,8),true,(138999/1000000)⟩, ⟨areaIndex (4,8,9),true,(31201/200000)⟩, ⟨areaIndex (0,4,8),true,(46627/500000)⟩,
   ⟨areaIndex (1,4,5),true,(159857/1000000)⟩, ⟨areaIndex (1,3,9),true,(58989/500000)⟩, ⟨areaIndex (1,2,3),true,(24729/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 52,[9, 385, 383, 371, 388, 33, 50],⟨areaIndex (3,5,7),true,(68259/500000)⟩⟩, .regular ⟨.polynomial 62,[24, 352, 21, 372, 375, 34, 340],⟨areaIndex (2,3,7),true,(6111/62500)⟩⟩,
   .regular ⟨.polynomial 63,[63, 351, 30, 40, 14, 354, 53],⟨areaIndex (1,5,8),true,(183229/1000000)⟩⟩, .regular ⟨.polynomial 64,[63, 352, 24, 41, 30, 355, 54],⟨areaIndex (2,5,8),true,(16783/100000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 350, 358, 4, 14, 352, 343],⟨areaIndex (3,7,8),true,(19999/200000)⟩⟩, .regular ⟨.polynomial 21,[8, 390, 376],⟨areaIndex (0,1,3),true,(349857/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 391, 4],⟨areaIndex (0,2,3),true,(82723/250000)⟩⟩, .regular ⟨.polynomial 23,[38, 15, 367],⟨areaIndex (0,2,4),true,(10169/25000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 16, 14],⟨areaIndex (0,3,4),true,(196769/500000)⟩⟩, .regular ⟨.polynomial 72,[17, 39, 357],⟨areaIndex (0,4,7),true,(330391/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[381, 42, 9],⟨areaIndex (1,3,5),true,(110763/250000)⟩⟩, .regular ⟨.polynomial 27,[379, 11, 359],⟨areaIndex (1,4,7),true,(82529/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(82529/250000)⟩, ⟨areaIndex (1,3,5),true,(110763/250000)⟩, ⟨areaIndex (0,4,7),true,(330391/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(196769/500000)⟩, ⟨areaIndex (0,2,4),true,(10169/25000)⟩, ⟨areaIndex (0,2,3),true,(82723/250000)⟩,
   ⟨areaIndex (0,1,3),true,(349857/1000000)⟩, ⟨areaIndex (3,7,8),true,(19999/200000)⟩, ⟨areaIndex (2,5,8),true,(16783/100000)⟩,
   ⟨areaIndex (1,5,8),true,(183229/1000000)⟩, ⟨areaIndex (2,3,7),true,(6111/62500)⟩, ⟨areaIndex (3,5,7),true,(68259/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 28,[12, 13, 358],⟨areaIndex (1,8,9),true,(361693/1000000)⟩⟩, .regular ⟨.polynomial 65,[11, 374, 46],⟨areaIndex (2,3,4),true,(379819/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[374, 10, 363],⟨areaIndex (2,4,5),true,(35383/100000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (0,1,3),false,(303231/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (0,3,4),false,(650143/1000000)⟩⟩, .regular ⟨.polynomial 32,[45],⟨areaIndex (0,1,4),false,(60103/200000)⟩⟩,
   .regular ⟨.polynomial 32,[30],⟨areaIndex (1,3,4),false,(219769/250000)⟩⟩, .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [22, 53] ⟨areaIndex (0,1,9),true,(103323/1000000)⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(620181/1000000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(64617/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 393, 407, 25, 4, 5],⟨areaIndex (0,4,7),false,(49683/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 394, 408, 26, 35, 4],⟨areaIndex (1,4,7),false,(590923/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(590923/1000000)⟩, ⟨areaIndex (0,4,7),false,(49683/100000)⟩, ⟨areaIndex (2,3,4),false,(64617/100000)⟩,
   ⟨areaIndex (2,4,5),false,(620181/1000000)⟩, ⟨areaIndex (0,1,9),true,(103323/1000000)⟩, ⟨areaIndex (1,3,4),false,(219769/250000)⟩,
   ⟨areaIndex (0,1,4),false,(60103/200000)⟩, ⟨areaIndex (0,3,4),false,(650143/1000000)⟩, ⟨areaIndex (0,1,3),false,(303231/500000)⟩,
   ⟨areaIndex (2,4,5),true,(35383/100000)⟩, ⟨areaIndex (2,3,4),true,(379819/1000000)⟩, ⟨areaIndex (1,8,9),true,(361693/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 372, 54, 32, 404, 28],⟨areaIndex (4,8,9),true,(157149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[369, 0, 49, 33, 416, 48, 399],⟨areaIndex (1,2,8),true,(40831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[62, 21, 26, 397, 400, 389, 45],⟨areaIndex (2,7,9),true,(62769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 375, 27, 395, 55, 60],⟨areaIndex (3,4,8),true,(139837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[367, 3, 15, 396, 40, 408],⟨areaIndex (0,4,8),true,(93419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[368, 4, 16, 397, 417, 412, 43],⟨areaIndex (0,5,8),true,(108867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[369, 5, 17, 398, 10, 374],⟨areaIndex (0,8,9),false,(123159/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[370, 6, 18, 399, 12, 41],⟨areaIndex (1,3,8),false,(620919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[371, 7, 19, 400, 371],⟨areaIndex (1,8,9),false,(161039/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[0, 379, 34, 33, 13, 2],⟨areaIndex (0,7,9),false,(187101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 380, 35, 34, 62, 6, 388],⟨areaIndex (3,4,7),true,(189619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[64, 30, 393, 33, 48, 24, 32],⟨areaIndex (1,5,7),true,(27071/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(27071/125000)⟩, ⟨areaIndex (3,4,7),true,(189619/1000000)⟩, ⟨areaIndex (0,7,9),false,(187101/500000)⟩,
   ⟨areaIndex (1,8,9),false,(161039/250000)⟩, ⟨areaIndex (1,3,8),false,(620919/1000000)⟩, ⟨areaIndex (0,8,9),false,(123159/200000)⟩,
   ⟨areaIndex (0,5,8),true,(108867/1000000)⟩, ⟨areaIndex (0,4,8),true,(93419/1000000)⟩, ⟨areaIndex (3,4,8),true,(139837/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(62769/500000)⟩, ⟨areaIndex (1,2,8),true,(40831/200000)⟩, ⟨areaIndex (4,8,9),true,(157149/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[373, 385, 388, 8, 29, 28, 53],⟨areaIndex (0,2,8),true,(22263/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[374, 386, 389, 9, 422, 27, 52],⟨areaIndex (0,7,8),true,(144891/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[33, 386],⟨areaIndex (1,3,4),true,(139969/200000)⟩⟩, .regular ⟨.polynomial 37,[2, 10, 399],⟨areaIndex (0,2,4),true,(409049/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[42, 11, 12],⟨areaIndex (0,3,4),true,(394541/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 3, 389],⟨areaIndex (0,4,7),true,(33131/100000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 420, 388],⟨areaIndex (0,8,9),true,(330891/1000000)⟩⟩, .regular ⟨.polynomial 40,[17, 411, 403],⟨areaIndex (1,2,4),true,(78031/200000)⟩⟩,
   .regular ⟨.polynomial 66,[415, 8, 43],⟨areaIndex (1,3,5),true,(223043/500000)⟩⟩, .regular ⟨.polynomial 42,[43, 406, 10],⟨areaIndex (2,3,4),true,(76079/200000)⟩⟩,
   .regular ⟨.polynomial 43,[407, 19, 50],⟨areaIndex (2,4,9),true,(14547/40000)⟩⟩, .regular ⟨.polynomial 44,[405, 20, 393],⟨areaIndex (2,8,9),true,(155769/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(155769/500000)⟩, ⟨areaIndex (2,4,9),true,(14547/40000)⟩, ⟨areaIndex (2,3,4),true,(76079/200000)⟩,
   ⟨areaIndex (1,3,5),true,(223043/500000)⟩, ⟨areaIndex (1,2,4),true,(78031/200000)⟩, ⟨areaIndex (0,8,9),true,(330891/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(33131/100000)⟩, ⟨areaIndex (0,3,4),true,(394541/1000000)⟩, ⟨areaIndex (0,2,4),true,(409049/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(139969/200000)⟩, ⟨areaIndex (0,7,8),true,(144891/1000000)⟩, ⟨areaIndex (0,2,8),true,(22263/100000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 2,[20, 400, 397],⟨areaIndex (3,4,5),true,(325837/1000000)⟩⟩, .regular ⟨.polynomial 45,[440, 432, 437, 9, 31],⟨areaIndex (0,2,5),true,(19421/125000)⟩⟩,
   .regular ⟨.polynomial 56,[44, 433, 438, 9, 32],⟨areaIndex (0,3,5),true,(230367/1000000)⟩⟩, .regular ⟨.polynomial 69,[439, 9, 54, 434, 33],⟨areaIndex (0,5,7),true,(76619/500000)⟩⟩,
   .regular ⟨.polynomial 3,[440, 432, 32, 435, 34],⟨areaIndex (0,5,9),true,(123373/500000)⟩⟩, .regular ⟨.polynomial 58,[47, 62, 441, 14, 393],⟨areaIndex (0,1,4),true,(122213/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 64, 428, 15, 393],⟨areaIndex (1,2,3),true,(124247/1000000)⟩⟩, .regular ⟨.polynomial 46,[0, 409, 16, 418, 33],⟨areaIndex (1,3,9),true,(118607/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 7, 439, 17, 39],⟨areaIndex (1,4,5),true,(2017/12500)⟩⟩, .regular ⟨.polynomial 70,[3, 32, 437, 425, 396],⟨areaIndex (0,4,8),true,(18729/200000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 62, 438, 406, 35],⟨areaIndex (4,8,9),true,(157263/1000000)⟩⟩, .regular ⟨.polynomial 48,[20, 407, 427, 24, 35],⟨areaIndex (3,4,8),true,(8749/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(8749/62500)⟩, ⟨areaIndex (4,8,9),true,(157263/1000000)⟩, ⟨areaIndex (0,4,8),true,(18729/200000)⟩,
   ⟨areaIndex (1,4,5),true,(2017/12500)⟩, ⟨areaIndex (1,3,9),true,(118607/1000000)⟩, ⟨areaIndex (1,2,3),true,(124247/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(122213/1000000)⟩, ⟨areaIndex (0,5,9),true,(123373/500000)⟩, ⟨areaIndex (0,5,7),true,(76619/500000)⟩,
   ⟨areaIndex (0,3,5),true,(230367/1000000)⟩, ⟨areaIndex (0,2,5),true,(19421/125000)⟩, ⟨areaIndex (3,4,5),true,(325837/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 59,[16, 438, 13, 63, 434, 18, 399],⟨areaIndex (0,2,7),true,(141659/1000000)⟩⟩, .regular ⟨.polynomial 12,[409, 5, 407, 22, 2, 432, 29],⟨areaIndex (4,7,9),true,(7307/50000)⟩⟩,
   .regular ⟨.polynomial 51,[56, 423, 433, 22, 447, 18, 40],⟨areaIndex (0,1,7),true,(82689/500000)⟩⟩, .regular ⟨.polynomial 60,[12, 423, 415, 23, 33, 17, 42],⟨areaIndex (0,3,8),true,(162659/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[435, 17, 415, 20, 8, 425, 42],⟨areaIndex (1,7,9),true,(25113/200000)⟩⟩, .regular ⟨.polynomial 16,[53, 417, 413, 20, 433, 64, 402],⟨areaIndex (1,7,8),true,(72669/500000)⟩⟩,
   .regular ⟨.polynomial 62,[22, 417, 19, 437, 440, 31, 405],⟨areaIndex (2,3,7),true,(9811/100000)⟩⟩, .regular ⟨.polynomial 64,[60, 416, 21, 37, 27, 419, 50],⟨areaIndex (2,5,8),true,(84771/500000)⟩⟩,
   .regular ⟨.polynomial 19,[29, 414, 422, 2, 12, 416, 407],⟨areaIndex (3,7,8),true,(4009/40000)⟩⟩, .regular ⟨.polynomial 21,[6, 454, 440],⟨areaIndex (0,1,3),true,(175689/500000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 455, 3],⟨areaIndex (0,2,3),true,(332769/1000000)⟩⟩, .regular ⟨.polynomial 23,[34, 13, 431],⟨areaIndex (0,2,4),true,(16371/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(16371/40000)⟩, ⟨areaIndex (0,2,3),true,(332769/1000000)⟩, ⟨areaIndex (0,1,3),true,(175689/500000)⟩,
   ⟨areaIndex (3,7,8),true,(4009/40000)⟩, ⟨areaIndex (2,5,8),true,(84771/500000)⟩, ⟨areaIndex (2,3,7),true,(9811/100000)⟩,
   ⟨areaIndex (1,7,8),true,(72669/500000)⟩, ⟨areaIndex (1,7,9),true,(25113/200000)⟩, ⟨areaIndex (0,3,8),true,(162659/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(82689/500000)⟩, ⟨areaIndex (4,7,9),true,(7307/50000)⟩, ⟨areaIndex (0,2,7),true,(141659/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 24,[8, 14, 12],⟨areaIndex (0,3,4),true,(6192/15625)⟩⟩, .regular ⟨.polynomial 72,[15, 35, 421],⟨areaIndex (0,4,7),true,(20721/62500)⟩⟩,
   .regular ⟨.polynomial 27,[442, 8, 422],⟨areaIndex (1,4,7),true,(165669/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 10, 421],⟨areaIndex (1,8,9),true,(363903/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 437, 41],⟨areaIndex (2,3,4),true,(380729/1000000)⟩⟩, .regular ⟨.polynomial 30,[437, 9, 426],⟨areaIndex (2,4,5),true,(177771/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (0,1,3),false,(9433/15625)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (0,3,4),false,(324311/500000)⟩⟩,
   .regular ⟨.polynomial 32,[41],⟨areaIndex (0,1,4),false,(60031/200000)⟩⟩, .regular ⟨.polynomial 32,[27],⟨areaIndex (1,3,4),false,(877787/1000000)⟩⟩,
   .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 48] ⟨areaIndex (0,1,9),true,(26221/250000)⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(619271/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(619271/1000000)⟩, ⟨areaIndex (0,1,9),true,(26221/250000)⟩, ⟨areaIndex (1,3,4),false,(877787/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(60031/200000)⟩, ⟨areaIndex (0,3,4),false,(324311/500000)⟩, ⟨areaIndex (0,1,3),false,(9433/15625)⟩,
   ⟨areaIndex (2,4,5),true,(177771/500000)⟩, ⟨areaIndex (2,3,4),true,(380729/1000000)⟩, ⟨areaIndex (1,8,9),true,(363903/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(165669/500000)⟩, ⟨areaIndex (0,4,7),true,(20721/62500)⟩, ⟨areaIndex (0,3,4),true,(6192/15625)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(322229/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 456, 470, 22, 4, 5],⟨areaIndex (0,4,7),false,(30939/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 457, 471, 23, 32, 4],⟨areaIndex (1,4,7),false,(14713/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 435, 49, 29, 467, 25],⟨areaIndex (4,8,9),true,(158027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[432, 0, 45, 30, 479, 44, 462],⟨areaIndex (1,2,8),true,(51179/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[57, 20, 23, 460, 463, 452, 41],⟨areaIndex (2,7,9),true,(31433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 438, 24, 458, 51, 55],⟨areaIndex (3,4,8),true,(35139/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[430, 3, 15, 459, 37, 471],⟨areaIndex (0,4,8),true,(18753/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[431, 4, 16, 460, 480, 475, 39],⟨areaIndex (0,5,8),true,(27247/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[432, 5, 17, 461, 11, 37],⟨areaIndex (1,3,8),false,(619063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[433, 6, 18, 462, 433],⟨areaIndex (1,8,9),false,(321639/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 441, 30, 29, 56, 4, 449],⟨areaIndex (3,4,7),true,(38003/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(38003/200000)⟩, ⟨areaIndex (1,8,9),false,(321639/500000)⟩, ⟨areaIndex (1,3,8),false,(619063/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(27247/250000)⟩, ⟨areaIndex (0,4,8),true,(18753/200000)⟩, ⟨areaIndex (3,4,8),true,(35139/250000)⟩,
   ⟨areaIndex (2,7,9),true,(31433/250000)⟩, ⟨areaIndex (1,2,8),true,(51179/250000)⟩, ⟨areaIndex (4,8,9),true,(158027/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(14713/25000)⟩, ⟨areaIndex (0,4,7),false,(30939/62500)⟩, ⟨areaIndex (2,3,4),false,(322229/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[433, 445, 448, 5, 25, 24, 46],⟨areaIndex (0,2,8),true,(14003/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[434, 446, 449, 6, 482, 23, 45],⟨areaIndex (0,7,8),true,(3637/25000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 446],⟨areaIndex (1,3,4),true,(28003/40000)⟩⟩, .regular ⟨.polynomial 37,[2, 7, 459],⟨areaIndex (0,2,4),true,(410813/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[36, 8, 9],⟨areaIndex (0,3,4),true,(19849/50000)⟩⟩, .regular ⟨.polynomial 38,[9, 3, 449],⟨areaIndex (0,4,7),true,(66449/200000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 480, 448],⟨areaIndex (0,8,9),true,(8287/25000)⟩⟩, .regular ⟨.polynomial 40,[14, 471, 463],⟨areaIndex (1,2,4),true,(97679/250000)⟩⟩,
   .regular ⟨.polynomial 42,[37, 465, 8],⟨areaIndex (2,3,4),true,(3049/8000)⟩⟩, .regular ⟨.polynomial 43,[466, 15, 43],⟨areaIndex (2,4,9),true,(45609/125000)⟩⟩,
   .regular ⟨.polynomial 44,[464, 16, 452],⟨areaIndex (2,8,9),true,(77933/250000)⟩⟩, .regular ⟨.polynomial 2,[16, 459, 456],⟨areaIndex (3,4,5),true,(81639/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(81639/250000)⟩, ⟨areaIndex (2,8,9),true,(77933/250000)⟩, ⟨areaIndex (2,4,9),true,(45609/125000)⟩,
   ⟨areaIndex (2,3,4),true,(3049/8000)⟩, ⟨areaIndex (1,2,4),true,(97679/250000)⟩, ⟨areaIndex (0,8,9),true,(8287/25000)⟩,
   ⟨areaIndex (0,4,7),true,(66449/200000)⟩, ⟨areaIndex (0,3,4),true,(19849/50000)⟩, ⟨areaIndex (0,2,4),true,(410813/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(28003/40000)⟩, ⟨areaIndex (0,7,8),true,(3637/25000)⟩, ⟨areaIndex (0,2,8),true,(14003/62500)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 45,[499, 491, 496, 8, 27],⟨areaIndex (0,2,5),true,(156101/1000000)⟩⟩, .regular ⟨.polynomial 56,[39, 492, 497, 8, 28],⟨areaIndex (0,3,5),true,(231871/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[498, 8, 47, 493, 29],⟨areaIndex (0,5,7),true,(154183/1000000)⟩⟩, .regular ⟨.polynomial 3,[499, 491, 28, 494, 30],⟨areaIndex (0,5,9),true,(123763/500000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 55, 500, 13, 452],⟨areaIndex (0,1,4),true,(61507/500000)⟩⟩, .regular ⟨.polynomial 5,[9, 57, 487, 14, 452],⟨areaIndex (1,2,3),true,(6231/50000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 468, 15, 477, 29],⟨areaIndex (1,3,9),true,(119009/1000000)⟩⟩, .regular ⟨.polynomial 47,[2, 7, 498, 16, 35],⟨areaIndex (1,4,5),true,(16231/100000)⟩⟩,
   .regular ⟨.polynomial 70,[3, 28, 496, 484, 455],⟨areaIndex (0,4,8),true,(93907/1000000)⟩⟩, .regular ⟨.polynomial 71,[0, 55, 497, 465, 31],⟨areaIndex (4,8,9),true,(19763/125000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 466, 486, 22, 31],⟨areaIndex (3,4,8),true,(28131/200000)⟩⟩, .regular ⟨.polynomial 73,[44, 55, 467, 49, 487, 504, 39],⟨areaIndex (1,7,8),true,(146807/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(146807/1000000)⟩, ⟨areaIndex (3,4,8),true,(28131/200000)⟩, ⟨areaIndex (4,8,9),true,(19763/125000)⟩,
   ⟨areaIndex (0,4,8),true,(93907/1000000)⟩, ⟨areaIndex (1,4,5),true,(16231/100000)⟩, ⟨areaIndex (1,3,9),true,(119009/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(6231/50000)⟩, ⟨areaIndex (0,1,4),true,(61507/500000)⟩, ⟨areaIndex (0,5,9),true,(123763/500000)⟩,
   ⟨areaIndex (0,5,7),true,(154183/1000000)⟩, ⟨areaIndex (0,3,5),true,(231871/1000000)⟩, ⟨areaIndex (0,2,5),true,(156101/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 59,[16, 498, 14, 57, 494, 18, 459],⟨areaIndex (0,2,7),true,(28531/200000)⟩⟩, .regular ⟨.polynomial 12,[469, 6, 467, 22, 3, 492, 27],⟨areaIndex (4,7,9),true,(367/2500)⟩⟩,
   .regular ⟨.polynomial 51,[52, 483, 493, 22, 507, 18, 37],⟨areaIndex (0,1,7),true,(41593/250000)⟩⟩, .regular ⟨.polynomial 60,[13, 483, 475, 23, 30, 18, 39],⟨areaIndex (0,3,8),true,(163591/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[495, 18, 475, 20, 9, 485, 39],⟨areaIndex (1,7,9),true,(12621/100000)⟩⟩, .regular ⟨.polynomial 62,[21, 476, 19, 496, 499, 29, 464],⟨areaIndex (2,3,7),true,(49167/500000)⟩⟩,
   .regular ⟨.polynomial 64,[55, 475, 21, 33, 26, 478, 46],⟨areaIndex (2,5,8),true,(34131/200000)⟩⟩, .regular ⟨.polynomial 19,[28, 473, 481, 7, 12, 475, 466],⟨areaIndex (3,7,8),true,(25111/250000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 513, 499],⟨areaIndex (0,1,3),true,(88093/250000)⟩⟩, .regular ⟨.polynomial 22,[8, 514, 3],⟨areaIndex (0,2,3),true,(333989/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 13, 490],⟨areaIndex (0,2,4),true,(82191/200000)⟩⟩, .regular ⟨.polynomial 24,[7, 14, 12],⟨areaIndex (0,3,4),true,(398153/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(398153/1000000)⟩, ⟨areaIndex (0,2,4),true,(82191/200000)⟩, ⟨areaIndex (0,2,3),true,(333989/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(88093/250000)⟩, ⟨areaIndex (3,7,8),true,(25111/250000)⟩, ⟨areaIndex (2,5,8),true,(34131/200000)⟩,
   ⟨areaIndex (2,3,7),true,(49167/500000)⟩, ⟨areaIndex (1,7,9),true,(12621/100000)⟩, ⟨areaIndex (0,3,8),true,(163591/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(41593/250000)⟩, ⟨areaIndex (4,7,9),true,(367/2500)⟩, ⟨areaIndex (0,2,7),true,(28531/200000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 72,[15, 34, 480],⟨areaIndex (0,4,7),true,(332387/1000000)⟩⟩, .regular ⟨.polynomial 27,[501, 13, 481],⟨areaIndex (1,4,7),true,(332807/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 9, 480],⟨areaIndex (1,8,9),true,(366017/1000000)⟩⟩, .regular ⟨.polynomial 65,[9, 496, 39],⟨areaIndex (2,3,4),true,(381349/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[496, 9, 485],⟨areaIndex (2,4,5),true,(71331/200000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (0,1,3),false,(601847/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (0,3,4),false,(161907/250000)⟩⟩, .regular ⟨.polynomial 32,[40],⟨areaIndex (0,1,4),false,(11997/40000)⟩⟩,
   .regular ⟨.polynomial 32,[27],⟨areaIndex (1,3,4),false,(438493/500000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(618651/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(128669/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 514, 528, 20, 3, 4],⟨areaIndex (0,4,7),false,(246913/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(246913/500000)⟩, ⟨areaIndex (2,3,4),false,(128669/200000)⟩, ⟨areaIndex (2,4,5),false,(618651/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(438493/500000)⟩, ⟨areaIndex (0,1,4),false,(11997/40000)⟩, ⟨areaIndex (0,3,4),false,(161907/250000)⟩,
   ⟨areaIndex (0,1,3),false,(601847/1000000)⟩, ⟨areaIndex (2,4,5),true,(71331/200000)⟩, ⟨areaIndex (2,3,4),true,(381349/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(366017/1000000)⟩, ⟨areaIndex (1,4,7),true,(332807/1000000)⟩, ⟨areaIndex (0,4,7),true,(332387/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 515, 529, 21, 31, 3],⟨areaIndex (1,4,7),false,(586947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 493, 47, 28, 525, 23],⟨areaIndex (4,8,9),true,(158613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[490, 0, 43, 29, 537, 42, 520],⟨areaIndex (1,2,8),true,(102563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[53, 19, 27, 518, 521, 510, 40],⟨areaIndex (2,7,9),true,(125859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 496, 28, 516, 49, 52],⟨areaIndex (3,4,8),true,(17629/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[488, 3, 14, 517, 36, 529],⟨areaIndex (0,4,8),true,(93987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[489, 4, 15, 518, 538, 533, 38],⟨areaIndex (0,5,8),true,(109069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[490, 5, 16, 519, 10, 36],⟨areaIndex (1,3,8),false,(61787/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[491, 6, 17, 520, 491],⟨areaIndex (1,8,9),false,(160673/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 499, 28, 33, 54, 4, 507],⟨areaIndex (3,4,7),true,(95139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[491, 503, 506, 5, 24, 23, 45],⟨areaIndex (0,2,8),true,(225009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[492, 504, 507, 6, 540, 22, 44],⟨areaIndex (0,7,8),true,(145893/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(145893/1000000)⟩, ⟨areaIndex (0,2,8),true,(225009/1000000)⟩, ⟨areaIndex (3,4,7),true,(95139/500000)⟩,
   ⟨areaIndex (1,8,9),false,(160673/250000)⟩, ⟨areaIndex (1,3,8),false,(61787/100000)⟩, ⟨areaIndex (0,5,8),true,(109069/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93987/1000000)⟩, ⟨areaIndex (3,4,8),true,(17629/125000)⟩, ⟨areaIndex (2,7,9),true,(125859/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(102563/500000)⟩, ⟨areaIndex (4,8,9),true,(158613/1000000)⟩, ⟨areaIndex (1,4,7),false,(586947/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 35,[28, 504],⟨areaIndex (1,3,4),true,(350147/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 7, 517],⟨areaIndex (0,2,4),true,(102999/250000)⟩⟩,
   .regular ⟨.polynomial 55,[34, 8, 9],⟨areaIndex (0,3,4),true,(39861/100000)⟩⟩, .regular ⟨.polynomial 39,[3, 537, 505],⟨areaIndex (0,8,9),true,(331893/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 528, 520],⟨areaIndex (1,2,4),true,(195563/500000)⟩⟩, .regular ⟨.polynomial 42,[35, 522, 7],⟨areaIndex (2,3,4),true,(95403/250000)⟩⟩,
   .regular ⟨.polynomial 43,[523, 14, 40],⟨areaIndex (2,4,9),true,(365659/1000000)⟩⟩, .regular ⟨.polynomial 44,[521, 15, 509],⟨areaIndex (2,8,9),true,(311859/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 516, 513],⟨areaIndex (3,4,5),true,(40879/125000)⟩⟩, .regular ⟨.polynomial 56,[36, 548, 553, 6, 25],⟨areaIndex (0,3,5),true,(116431/500000)⟩⟩,
   .regular ⟨.polynomial 58,[37, 50, 554, 9, 506],⟨areaIndex (0,1,4),true,(24707/200000)⟩⟩, .regular ⟨.polynomial 5,[6, 52, 541, 10, 506],⟨areaIndex (1,2,3),true,(124873/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(124873/1000000)⟩, ⟨areaIndex (0,1,4),true,(24707/200000)⟩, ⟨areaIndex (0,3,5),true,(116431/500000)⟩,
   ⟨areaIndex (3,4,5),true,(40879/125000)⟩, ⟨areaIndex (2,8,9),true,(311859/1000000)⟩, ⟨areaIndex (2,4,9),true,(365659/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(95403/250000)⟩, ⟨areaIndex (1,2,4),true,(195563/500000)⟩, ⟨areaIndex (0,8,9),true,(331893/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(39861/100000)⟩, ⟨areaIndex (0,2,4),true,(102999/250000)⟩, ⟨areaIndex (1,3,4),true,(350147/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 46,[0, 522, 11, 531, 25],⟨areaIndex (1,3,9),true,(119283/1000000)⟩⟩, .regular ⟨.polynomial 47,[2, 4, 552, 12, 30],⟨areaIndex (1,4,5),true,(2546/15625)⟩⟩,
   .regular ⟨.polynomial 70,[3, 24, 550, 538, 509],⟨areaIndex (0,4,8),true,(294/3125)⟩⟩, .regular ⟨.polynomial 71,[0, 49, 551, 519, 27],⟨areaIndex (4,8,9),true,(31733/200000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 520, 540, 18, 27],⟨areaIndex (3,4,8),true,(35277/250000)⟩⟩, .regular ⟨.polynomial 73,[39, 49, 521, 44, 541, 558, 34],⟨areaIndex (1,7,8),true,(74011/500000)⟩⟩,
   .regular ⟨.polynomial 12,[522, 5, 520, 17, 2, 545, 22],⟨areaIndex (4,7,9),true,(73621/500000)⟩⟩, .regular ⟨.polynomial 51,[46, 536, 546, 17, 560, 14, 32],⟨areaIndex (0,1,7),true,(83517/500000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 536, 528, 18, 25, 14, 34],⟨areaIndex (0,3,8),true,(82109/500000)⟩⟩, .regular ⟨.polynomial 61,[548, 14, 528, 16, 8, 538, 34],⟨areaIndex (1,7,9),true,(126641/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[48, 527, 16, 27, 20, 530, 39],⟨areaIndex (2,5,8),true,(2678/15625)⟩⟩, .regular ⟨.polynomial 19,[22, 525, 533, 5, 10, 527, 518],⟨areaIndex (3,7,8),true,(100621/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(100621/1000000)⟩, ⟨areaIndex (2,5,8),true,(2678/15625)⟩, ⟨areaIndex (1,7,9),true,(126641/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(82109/500000)⟩, ⟨areaIndex (0,1,7),true,(83517/500000)⟩, ⟨areaIndex (4,7,9),true,(73621/500000)⟩,
   ⟨areaIndex (1,7,8),true,(74011/500000)⟩, ⟨areaIndex (3,4,8),true,(35277/250000)⟩, ⟨areaIndex (4,8,9),true,(31733/200000)⟩,
   ⟨areaIndex (0,4,8),true,(294/3125)⟩, ⟨areaIndex (1,4,5),true,(2546/15625)⟩, ⟨areaIndex (1,3,9),true,(119283/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 21,[4, 565, 551],⟨areaIndex (0,1,3),true,(176517/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 10, 8],⟨areaIndex (0,3,4),true,(199703/500000)⟩⟩,
   .regular ⟨.polynomial 27,[550, 8, 530],⟨areaIndex (1,4,7),true,(167011/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 5, 529],⟨areaIndex (1,8,9),true,(367663/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[544, 5, 533],⟨areaIndex (2,4,5),true,(22337/62500)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (0,1,3),false,(300297/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (0,3,4),false,(323483/500000)⟩⟩, .regular ⟨.polynomial 32,[30],⟨areaIndex (0,1,4),false,(149853/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3],⟨areaIndex (2,3,4),false,(40163/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[3, 560, 574, 13, 1, 2],⟨areaIndex (0,4,7),false,(246507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[0, 538, 34, 19, 574, 544, 541],⟨areaIndex (3,8,9),true,(64043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 539, 35, 20, 571, 16],⟨areaIndex (4,8,9),true,(15901/100000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(15901/100000)⟩, ⟨areaIndex (3,8,9),true,(64043/500000)⟩, ⟨areaIndex (0,4,7),false,(246507/500000)⟩,
   ⟨areaIndex (2,3,4),false,(40163/62500)⟩, ⟨areaIndex (0,1,4),false,(149853/500000)⟩, ⟨areaIndex (0,3,4),false,(323483/500000)⟩,
   ⟨areaIndex (0,1,3),false,(300297/500000)⟩, ⟨areaIndex (2,4,5),true,(22337/62500)⟩, ⟨areaIndex (1,8,9),true,(367663/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(167011/500000)⟩, ⟨areaIndex (0,3,4),true,(199703/500000)⟩, ⟨areaIndex (0,1,3),true,(176517/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[536, 0, 32, 21, 583, 31, 566],⟨areaIndex (1,2,8),true,(205421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[41, 13, 19, 564, 567, 556, 29],⟨areaIndex (2,7,9),true,(62971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[533, 2, 10, 562, 533],⟨areaIndex (1,8,9),false,(128459/200000)⟩⟩, .regular ⟨.polynomial 35,[15, 543],⟨areaIndex (1,3,4),true,(700471/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 564, 556],⟨areaIndex (1,2,4),true,(391421/1000000)⟩⟩, .regular ⟨.polynomial 43,[558, 3, 22],⟨areaIndex (2,4,9),true,(45773/125000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 28, 586, 2, 538],⟨areaIndex (0,1,4),true,(61943/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 30, 573, 3, 538],⟨areaIndex (1,2,3),true,(2501/20000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 554, 4, 563, 11],⟨areaIndex (1,3,9),true,(119471/1000000)⟩⟩, .regular ⟨.polynomial 70,[2, 9, 581, 569, 540],⟨areaIndex (0,4,8),true,(94197/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 27, 582, 550, 12],⟨areaIndex (4,8,9),true,(31809/200000)⟩⟩, .regular ⟨.polynomial 73,[20, 26, 551, 22, 571, 588, 16],⟨areaIndex (1,7,8),true,(1489/10000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(1489/10000)⟩, ⟨areaIndex (4,8,9),true,(31809/200000)⟩, ⟨areaIndex (0,4,8),true,(94197/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(119471/1000000)⟩, ⟨areaIndex (1,2,3),true,(2501/20000)⟩, ⟨areaIndex (0,1,4),true,(61943/500000)⟩,
   ⟨areaIndex (2,4,9),true,(45773/125000)⟩, ⟨areaIndex (1,2,4),true,(391421/1000000)⟩, ⟨areaIndex (1,3,4),true,(700471/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(128459/200000)⟩, ⟨areaIndex (2,7,9),true,(62971/500000)⟩, ⟨areaIndex (1,2,8),true,(205421/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 61,[575, 6, 555, 7, 3, 565, 15],⟨areaIndex (1,7,9),true,(31733/250000)⟩⟩, .regular ⟨.polynomial 20,[9, 551, 22, 14, 576, 2, 10],⟨areaIndex (3,4,7),true,(95531/500000)⟩⟩,
   .regular ⟨.polynomial 27,[574, 2, 554],⟨areaIndex (1,4,7),true,(3349/10000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(3349/10000)⟩, ⟨areaIndex (3,4,7),true,(95531/500000)⟩, ⟨areaIndex (1,7,9),true,(31733/250000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (1,2,4),true,(391421/1000000)⟩, ⟨areaIndex (1,3,4),true,(700471/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(3349/10000)⟩, ⟨areaIndex (1,7,9),true,(31733/250000)⟩, ⟨areaIndex (3,4,7),true,(95531/500000)⟩]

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
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmmStage1
