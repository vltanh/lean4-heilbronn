module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((119863/1000000),(807987/1000000)), ((21133/200000),(907/1000)), ((4883/20000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(26065194889/31400000000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(5907279113/40000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (5907279113/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 0 2 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 3 4 7 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 0 1 3 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 1 3 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 4 2 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 5 1 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 2 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 7 1 2 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 8 0 2 3 4

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 2 3 4 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 8 9 2 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (3,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,4,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 3 1 2 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 4 0 1 3 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 7 0 1 3 4

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 7 1 3 4 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 3 5 1 2 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 3 7 0 1 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 3 8 0 2 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 4 8 0 2 3 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,4,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((-1),[(4,5,7),(2,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(2,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((1),[(0,2,3),(0,2,5)]), ((-110889/40000),[(0,2,3)]), ((110889/40000),[(2,3,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (833/1000)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation58 : Relation := .fan (0,3,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 1 5 0 2 3 4

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,3,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 3 1 4 7 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 3 2 4 7 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (1,3,4) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (1,3,5) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (2,3,4) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 4 3 5 8 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 7 8 0 2 4 5

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 8 9 0 2 4 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (1,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,4,9) 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 1 5 0 2 4 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def terms83 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation84 : Relation := .fan (4,5,9) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (2,3,5,7)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (4,5,8,9)

def clause88 : Clause := [(relation88.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   clause83_holds S hs,
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 27, 22],⟨areaIndex (2,3,8),false,(683539/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 25, 13],⟨areaIndex (2,4,7),false,(322051/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 29, 13],⟨areaIndex (2,8,9),false,(322051/500000)⟩⟩, .regular ⟨.polynomial 3,[59, 29, 54, 43, 10],⟨areaIndex (1,2,4),true,(11279/100000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 30, 33, 32, 6],⟨areaIndex (2,7,9),true,(20813/200000)⟩⟩, .regular ⟨.polynomial 5,[37, 22, 35, 27, 4],⟨areaIndex (3,4,7),true,(26769/250000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 29, 53, 45, 12],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 7,[58, 30, 54, 39, 13],⟨areaIndex (2,4,5),true,(3893/31250)⟩⟩,
   .regular ⟨.polynomial 8,[40, 21, 35, 2, 6],⟨areaIndex (3,4,8),true,(23133/200000)⟩⟩, .regular ⟨.polynomial 9,[36, 21, 35, 22, 7],⟨areaIndex (4,8,9),true,(3551/31250)⟩⟩,
   .regular ⟨.polynomial 10,[36, 20, 5, 0, 7],⟨areaIndex (4,7,9),true,(118563/1000000)⟩⟩, .regular ⟨.polynomial 11,[62, 48, 39, 66, 57, 54, 16],⟨areaIndex (0,2,7),true,(32853/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(32853/250000)⟩, ⟨areaIndex (4,7,9),true,(118563/1000000)⟩, ⟨areaIndex (4,8,9),true,(3551/31250)⟩,
   ⟨areaIndex (3,4,8),true,(23133/200000)⟩, ⟨areaIndex (2,4,5),true,(3893/31250)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩,
   ⟨areaIndex (3,4,7),true,(26769/250000)⟩, ⟨areaIndex (2,7,9),true,(20813/200000)⟩, ⟨areaIndex (1,2,4),true,(11279/100000)⟩,
   ⟨areaIndex (2,8,9),false,(322051/500000)⟩, ⟨areaIndex (2,4,7),false,(322051/500000)⟩, ⟨areaIndex (2,3,8),false,(683539/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 48, 1, 55, 38, 49, 17],⟨areaIndex (2,7,9),true,(113513/1000000)⟩⟩, .regular ⟨.polynomial 13,[26, 42, 23, 45, 3, 43, 12],⟨areaIndex (4,7,9),true,(15317/125000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 42, 51, 65, 63, 10, 16],⟨areaIndex (0,1,7),true,(58689/500000)⟩⟩, .regular ⟨.polynomial 15,[52, 41, 31, 11, 51, 43, 17],⟨areaIndex (1,7,9),true,(3629/31250)⟩⟩,
   .regular ⟨.polynomial 16,[41, 37, 26, 48, 3, 7, 13],⟨areaIndex (3,4,7),true,(2094/15625)⟩⟩, .regular ⟨.polynomial 17,[52, 36, 30, 55, 51, 37, 17],⟨areaIndex (1,7,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 37, 31, 49, 45, 38, 18],⟨areaIndex (2,7,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 35, 45, 56, 59, 2, 22],⟨areaIndex (2,3,7),true,(19567/200000)⟩⟩,
   .regular ⟨.polynomial 20,[72, 34, 52, 64, 71, 39, 26],⟨areaIndex (2,5,8),true,(122783/1000000)⟩⟩, .regular ⟨.polynomial 21,[53, 31, 42, 2, 50, 34, 22],⟨areaIndex (3,7,8),true,(25557/250000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 32, 50, 37, 2, 12, 19],⟨areaIndex (3,4,7),true,(39437/250000)⟩⟩, .regular ⟨.polynomial 23,[8, 72, 60],⟨areaIndex (0,1,3),true,(151689/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(151689/500000)⟩, ⟨areaIndex (3,4,7),true,(39437/250000)⟩, ⟨areaIndex (3,7,8),true,(25557/250000)⟩,
   ⟨areaIndex (2,5,8),true,(122783/1000000)⟩, ⟨areaIndex (2,3,7),true,(19567/200000)⟩, ⟨areaIndex (2,7,8),true,(125473/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(125473/1000000)⟩, ⟨areaIndex (3,4,7),true,(2094/15625)⟩, ⟨areaIndex (1,7,9),true,(3629/31250)⟩,
   ⟨areaIndex (0,1,7),true,(58689/500000)⟩, ⟨areaIndex (4,7,9),true,(15317/125000)⟩, ⟨areaIndex (2,7,9),true,(113513/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[12, 73, 4],⟨areaIndex (0,2,3),true,(322247/1000000)⟩⟩, .regular ⟨.polynomial 25,[30, 62, 2],⟨areaIndex (1,4,7),false,(643557/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 8, 39],⟨areaIndex (1,4,7),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 11, 37],⟨areaIndex (1,8,9),true,(334601/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 9, 6],⟨areaIndex (2,3,8),true,(10173/31250)⟩⟩, .regular ⟨.polynomial 29,[56, 10, 42],⟨areaIndex (2,4,7),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 17, 40],⟨areaIndex (2,8,9),true,(165993/500000)⟩⟩, .regular ⟨.polynomial 31,[22, 50, 45],⟨areaIndex (3,4,5),true,(60333/200000)⟩⟩,
   .regular ⟨.polynomial 32,[0],⟨areaIndex (2,3,5),false,(139667/200000)⟩⟩, .regular ⟨.polynomial 33,[65],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[42, 14, 83, 22, 78, 13, 53],⟨areaIndex (5,7,8),true,(96079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[40, 12, 8, 72, 75, 64, 61],⟨areaIndex (2,7,9),true,(77749/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(77749/500000)⟩, ⟨areaIndex (5,7,8),true,(96079/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(139667/200000)⟩, ⟨areaIndex (3,4,5),true,(60333/200000)⟩, ⟨areaIndex (2,8,9),true,(165993/500000)⟩,
   ⟨areaIndex (2,4,7),true,(311473/1000000)⟩, ⟨areaIndex (2,3,8),true,(10173/31250)⟩, ⟨areaIndex (1,8,9),true,(334601/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(311473/1000000)⟩, ⟨areaIndex (1,4,7),false,(643557/1000000)⟩, ⟨areaIndex (0,2,3),true,(322247/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[10, 49, 18, 70, 75, 13],⟨areaIndex (3,4,8),true,(24617/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[11, 50, 19, 71, 70, 23],⟨areaIndex (4,8,9),true,(117997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[41, 0, 10, 72, 41],⟨areaIndex (1,8,9),false,(170827/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 49, 23, 21, 78, 2, 60],⟨areaIndex (3,4,7),true,(17991/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[42, 0, 10, 20, 96, 16, 94],⟨areaIndex (0,1,7),true,(84893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[43, 1, 11, 21, 16, 92],⟨areaIndex (0,2,7),true,(66023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[44, 2, 12, 22, 44],⟨areaIndex (2,4,7),false,(295897/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[45, 3, 13, 23, 10, 11],⟨areaIndex (3,5,7),false,(13427/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[46, 7, 71, 15, 86, 82, 37],⟨areaIndex (1,5,8),true,(33549/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[2, 58, 26, 72, 77, 5],⟨areaIndex (3,4,8),true,(68667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[3, 59, 27, 73, 72, 32],⟨areaIndex (4,8,9),true,(64159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[48, 0, 16, 74, 43, 80],⟨areaIndex (1,4,8),true,(95187/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(95187/1000000)⟩, ⟨areaIndex (4,8,9),true,(64159/500000)⟩, ⟨areaIndex (3,4,8),true,(68667/500000)⟩,
   ⟨areaIndex (1,5,8),true,(33549/250000)⟩, ⟨areaIndex (3,5,7),false,(13427/40000)⟩, ⟨areaIndex (2,4,7),false,(295897/500000)⟩,
   ⟨areaIndex (0,2,7),true,(66023/500000)⟩, ⟨areaIndex (0,1,7),true,(84893/500000)⟩, ⟨areaIndex (3,4,7),true,(17991/100000)⟩,
   ⟨areaIndex (1,8,9),false,(170827/250000)⟩, ⟨areaIndex (4,8,9),true,(117997/1000000)⟩, ⟨areaIndex (3,4,8),true,(24617/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[49, 1, 17, 75, 49],⟨areaIndex (2,8,9),false,(38049/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 59, 13, 30, 81, 3, 70],⟨areaIndex (3,4,7),true,(98067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[1, 60, 14, 31, 76, 3],⟨areaIndex (4,7,9),true,(138793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[51, 65, 70, 5, 100, 97, 96],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 65],⟨areaIndex (1,3,4),true,(351039/500000)⟩⟩, .regular ⟨.polynomial 35,[31, 66],⟨areaIndex (2,3,4),true,(351039/500000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 103, 91],⟨areaIndex (0,1,3),true,(177893/500000)⟩⟩, .regular ⟨.polynomial 37,[13, 104, 35],⟨areaIndex (0,2,3),true,(322881/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 38, 69],⟨areaIndex (1,4,7),true,(15683/50000)⟩⟩, .regular ⟨.polynomial 1,[58, 21, 6],⟨areaIndex (2,4,7),false,(535811/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 77, 72],⟨areaIndex (3,4,5),true,(161667/500000)⟩⟩, .regular ⟨.polynomial 40,[73, 72, 24],⟨areaIndex (4,5,7),true,(282079/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(282079/1000000)⟩, ⟨areaIndex (3,4,5),true,(161667/500000)⟩, ⟨areaIndex (2,4,7),false,(535811/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(15683/50000)⟩, ⟨areaIndex (0,2,3),true,(322881/1000000)⟩, ⟨areaIndex (0,1,3),true,(177893/500000)⟩,
   ⟨areaIndex (2,3,4),true,(351039/500000)⟩, ⟨areaIndex (1,3,4),true,(351039/500000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩,
   ⟨areaIndex (4,7,9),true,(138793/1000000)⟩, ⟨areaIndex (3,4,7),true,(98067/500000)⟩, ⟨areaIndex (2,8,9),false,(38049/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[5, 53, 113, 7, 64],⟨areaIndex (0,1,4),true,(6609/62500)⟩⟩, .regular ⟨.polynomial 42,[5, 53, 111, 7, 28],⟨areaIndex (0,2,4),true,(151097/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[68, 29, 6, 3, 8],⟨areaIndex (0,3,5),false,(10869/15625)⟩⟩, .regular ⟨.polynomial 44,[68, 30, 106, 4, 9],⟨areaIndex (1,3,5),false,(211677/250000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 5, 111, 11, 70],⟨areaIndex (1,4,5),true,(117199/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 6, 112, 11, 31],⟨areaIndex (0,3,4),true,(46629/125000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 7, 113, 12, 72],⟨areaIndex (2,4,5),true,(5379/40000)⟩⟩, .regular ⟨.polynomial 8,[13, 80, 94, 17, 9],⟨areaIndex (3,4,8),true,(155901/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[95, 17, 94, 81, 10],⟨areaIndex (4,8,9),true,(72273/500000)⟩⟩, .regular ⟨.polynomial 45,[119, 10, 116, 100, 35],⟨areaIndex (0,3,5),true,(14043/62500)⟩⟩,
   .regular ⟨.polynomial 45,[7, 36, 117, 101, 11],⟨areaIndex (0,2,5),false,(538681/1000000)⟩⟩, .regular ⟨.polynomial 10,[97, 81, 35, 2, 22],⟨areaIndex (4,7,9),true,(71469/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(71469/500000)⟩, ⟨areaIndex (0,2,5),false,(538681/1000000)⟩, ⟨areaIndex (0,3,5),true,(14043/62500)⟩,
   ⟨areaIndex (4,8,9),true,(72273/500000)⟩, ⟨areaIndex (3,4,8),true,(155901/1000000)⟩, ⟨areaIndex (2,4,5),true,(5379/40000)⟩,
   ⟨areaIndex (0,3,4),true,(46629/125000)⟩, ⟨areaIndex (1,4,5),true,(117199/1000000)⟩, ⟨areaIndex (1,3,5),false,(211677/250000)⟩,
   ⟨areaIndex (0,3,5),false,(10869/15625)⟩, ⟨areaIndex (0,2,4),true,(151097/1000000)⟩, ⟨areaIndex (0,1,4),true,(6609/62500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[68, 120, 98, 17, 112, 6, 75],⟨areaIndex (0,2,3),true,(163309/500000)⟩⟩, .regular ⟨.polynomial 47,[18, 6, 3, 69, 126, 19, 9],⟨areaIndex (0,2,4),true,(163551/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 44, 8, 115, 13, 54, 79],⟨areaIndex (0,2,7),true,(6971/40000)⟩⟩, .regular ⟨.polynomial 49,[16, 116, 10, 55, 113, 45, 80],⟨areaIndex (2,5,7),true,(191319/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[79, 43, 72, 94, 116, 17, 102],⟨areaIndex (1,3,5),false,(841449/1000000)⟩⟩, .regular ⟨.polynomial 17,[20, 96, 90, 115, 29, 97, 77],⟨areaIndex (1,7,8),true,(6567/50000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 97, 91, 109, 105, 98, 78],⟨areaIndex (2,7,8),true,(32661/250000)⟩⟩, .regular ⟨.polynomial 51,[14, 128, 126, 116, 132, 29, 35],⟨areaIndex (0,1,4),true,(1759/15625)⟩⟩,
   .regular ⟨.polynomial 19,[76, 96, 106, 117, 120, 30, 83],⟨areaIndex (2,3,7),true,(20859/200000)⟩⟩, .regular ⟨.polynomial 52,[7, 100, 128, 52, 131, 13, 47],⟨areaIndex (0,3,8),true,(7841/40000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 96, 12, 109, 132, 14, 49],⟨areaIndex (0,4,8),true,(94181/1000000)⟩⟩, .regular ⟨.polynomial 21,[29, 93, 104, 4, 112, 96, 84],⟨areaIndex (3,7,8),true,(3241/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(3241/31250)⟩, ⟨areaIndex (0,4,8),true,(94181/1000000)⟩, ⟨areaIndex (0,3,8),true,(7841/40000)⟩,
   ⟨areaIndex (2,3,7),true,(20859/200000)⟩, ⟨areaIndex (0,1,4),true,(1759/15625)⟩, ⟨areaIndex (2,7,8),true,(32661/250000)⟩,
   ⟨areaIndex (1,7,8),true,(6567/50000)⟩, ⟨areaIndex (1,3,5),false,(841449/1000000)⟩, ⟨areaIndex (2,5,7),true,(191319/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6971/40000)⟩, ⟨areaIndex (0,2,4),true,(163551/1000000)⟩, ⟨areaIndex (0,2,3),true,(163309/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[9, 133, 3],⟨areaIndex (0,2,3),true,(37157/100000)⟩⟩, .regular ⟨.polynomial 54,[2, 33, 98],⟨areaIndex (0,4,7),true,(309799/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 7, 2],⟨areaIndex (2,3,8),true,(338651/1000000)⟩⟩, .regular ⟨.polynomial 29,[114, 8, 100],⟨areaIndex (2,4,7),true,(79161/250000)⟩⟩,
   .regular ⟨.polynomial 55,[89, 52, 16],⟨areaIndex (2,4,7),false,(265833/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 53, 99],⟨areaIndex (2,8,9),true,(189571/500000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 109, 104],⟨areaIndex (3,4,5),true,(341901/1000000)⟩⟩, .support 56 ⟨areaIndex (4,5,7), areaIndex (2,4,7), areaIndex (2,4,5), (1023/1000)⟩ [31, 2] ⟨areaIndex (2,4,5),true,(67739/500000)⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,3,5),false,(658099/1000000)⟩⟩, .regular ⟨.polynomial 33,[39],⟨areaIndex (2,4,5),false,(148961/500000)⟩⟩,
   .regular ⟨.polynomial 33,[2],⟨areaIndex (2,3,4),false,(432261/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[104, 132, 144, 54, 139, 50, 114],⟨areaIndex (5,7,8),true,(97351/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(97351/1000000)⟩, ⟨areaIndex (2,3,4),false,(432261/500000)⟩, ⟨areaIndex (2,4,5),false,(148961/500000)⟩,
   ⟨areaIndex (2,3,5),false,(658099/1000000)⟩, ⟨areaIndex (2,4,5),true,(67739/500000)⟩, ⟨areaIndex (3,4,5),true,(341901/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(189571/500000)⟩, ⟨areaIndex (2,4,7),false,(265833/500000)⟩, ⟨areaIndex (2,4,7),true,(79161/250000)⟩,
   ⟨areaIndex (2,3,8),true,(338651/1000000)⟩, ⟨areaIndex (0,4,7),true,(309799/1000000)⟩, ⟨areaIndex (0,2,3),true,(37157/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[1, 46, 8, 15, 152, 41, 16],⟨areaIndex (0,1,7),true,(19161/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 47, 9, 16, 147, 27, 144],⟨areaIndex (0,5,7),true,(8827/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 48, 10, 17, 5, 7],⟨areaIndex (3,5,7),false,(148211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 31, 126, 12, 149, 29, 146],⟨areaIndex (0,5,8),true,(53583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[11, 113, 21, 127, 46, 50],⟨areaIndex (3,4,8),true,(39279/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[12, 114, 22, 128, 127, 29],⟨areaIndex (4,8,9),true,(73199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[103, 0, 12, 129, 98, 135],⟨areaIndex (1,4,8),true,(97643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[104, 1, 13, 130, 104],⟨areaIndex (2,8,9),false,(36919/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 114, 68, 25, 50, 3, 125],⟨areaIndex (3,4,7),true,(20577/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[1, 115, 69, 26, 131, 3],⟨areaIndex (4,7,9),true,(739/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[106, 120, 125, 5, 155, 20, 8],⟨areaIndex (0,7,8),true,(140497/1000000)⟩⟩, .support 57 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [14, 36] ⟨areaIndex (0,2,3),false,(408409/500000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(408409/500000)⟩, ⟨areaIndex (0,7,8),true,(140497/1000000)⟩, ⟨areaIndex (4,7,9),true,(739/5000)⟩,
   ⟨areaIndex (3,4,7),true,(20577/100000)⟩, ⟨areaIndex (2,8,9),false,(36919/62500)⟩, ⟨areaIndex (1,4,8),true,(97643/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(73199/500000)⟩, ⟨areaIndex (3,4,8),true,(39279/250000)⟩, ⟨areaIndex (0,5,8),true,(53583/500000)⟩,
   ⟨areaIndex (3,5,7),false,(148211/500000)⟩, ⟨areaIndex (0,5,7),true,(8827/62500)⟩, ⟨areaIndex (0,1,7),true,(19161/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[24, 121],⟨areaIndex (1,3,4),true,(351781/500000)⟩⟩, .regular ⟨.polynomial 35,[25, 122],⟨areaIndex (2,3,4),true,(351781/500000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 159, 147],⟨areaIndex (0,1,3),true,(37761/100000)⟩⟩, .regular ⟨.polynomial 58,[29, 28, 10],⟨areaIndex (0,3,4),true,(223661/500000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 34, 125],⟨areaIndex (1,4,7),true,(321983/1000000)⟩⟩, .regular ⟨.polynomial 1,[114, 77, 7],⟨areaIndex (2,4,7),false,(131701/250000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 133, 128],⟨areaIndex (3,4,5),true,(85779/250000)⟩⟩, .regular ⟨.polynomial 40,[129, 128, 19],⟨areaIndex (4,5,7),true,(283351/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 51, 169, 7, 39],⟨areaIndex (0,1,4),true,(65177/500000)⟩⟩, .regular ⟨.polynomial 42,[32, 25, 167, 7, 24],⟨areaIndex (0,2,4),true,(175917/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[161, 26, 160, 8, 25],⟨areaIndex (1,2,4),true,(118569/1000000)⟩⟩, .regular ⟨.polynomial 43,[125, 26, 34, 4, 9],⟨areaIndex (0,3,5),false,(306391/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(306391/500000)⟩, ⟨areaIndex (1,2,4),true,(118569/1000000)⟩, ⟨areaIndex (0,2,4),true,(175917/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(65177/500000)⟩, ⟨areaIndex (4,5,7),true,(283351/1000000)⟩, ⟨areaIndex (3,4,5),true,(85779/250000)⟩,
   ⟨areaIndex (2,4,7),false,(131701/250000)⟩, ⟨areaIndex (1,4,7),true,(321983/1000000)⟩, ⟨areaIndex (0,3,4),true,(223661/500000)⟩,
   ⟨areaIndex (0,1,3),true,(37761/100000)⟩, ⟨areaIndex (2,3,4),true,(351781/500000)⟩, ⟨areaIndex (1,3,4),true,(351781/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[125, 27, 163, 5, 10],⟨areaIndex (1,3,5),false,(395581/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 6, 168, 12, 127],⟨areaIndex (1,4,5),true,(64887/500000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 7, 169, 12, 128],⟨areaIndex (2,4,5),true,(148191/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 21, 156, 150, 124],⟨areaIndex (1,4,8),true,(49331/500000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 137, 151, 19, 10],⟨areaIndex (3,4,8),true,(16053/100000)⟩⟩, .regular ⟨.polynomial 9,[152, 19, 151, 138, 11],⟨areaIndex (4,8,9),true,(2322/15625)⟩⟩,
   .regular ⟨.polynomial 45,[176, 11, 173, 157, 32],⟨areaIndex (0,3,5),true,(59239/250000)⟩⟩, .regular ⟨.polynomial 45,[7, 33, 174, 158, 12],⟨areaIndex (0,2,5),false,(104831/250000)⟩⟩,
   .regular ⟨.polynomial 61,[178, 12, 175, 52, 34],⟨areaIndex (0,5,7),true,(74087/500000)⟩⟩, .regular ⟨.polynomial 10,[155, 139, 93, 3, 25],⟨areaIndex (4,7,9),true,(74191/500000)⟩⟩,
   .regular ⟨.polynomial 62,[45, 8, 20, 183, 18, 172, 9],⟨areaIndex (0,2,4),true,(196233/1000000)⟩⟩, .regular ⟨.polynomial 48,[20, 43, 19, 172, 14, 50, 136],⟨areaIndex (0,2,7),true,(97709/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(97709/500000)⟩, ⟨areaIndex (0,2,4),true,(196233/1000000)⟩, ⟨areaIndex (4,7,9),true,(74191/500000)⟩,
   ⟨areaIndex (0,5,7),true,(74087/500000)⟩, ⟨areaIndex (0,2,5),false,(104831/250000)⟩, ⟨areaIndex (0,3,5),true,(59239/250000)⟩,
   ⟨areaIndex (4,8,9),true,(2322/15625)⟩, ⟨areaIndex (3,4,8),true,(16053/100000)⟩, ⟨areaIndex (1,4,8),true,(49331/500000)⟩,
   ⟨areaIndex (2,4,5),true,(148191/1000000)⟩, ⟨areaIndex (1,4,5),true,(64887/500000)⟩, ⟨areaIndex (1,3,5),false,(395581/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[17, 173, 10, 51, 170, 44, 137],⟨areaIndex (2,5,7),true,(39619/200000)⟩⟩, .regular ⟨.polynomial 50,[136, 40, 14, 151, 173, 18, 159],⟨areaIndex (1,3,5),false,(393087/500000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 153, 147, 172, 10, 154, 134],⟨areaIndex (1,7,8),true,(133219/1000000)⟩⟩, .regular ⟨.polynomial 18,[47, 154, 148, 166, 162, 155, 135],⟨areaIndex (2,7,8),true,(131467/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 185, 183, 173, 189, 31, 37],⟨areaIndex (0,1,4),true,(33613/250000)⟩⟩, .regular ⟨.polynomial 19,[18, 153, 163, 174, 177, 32, 140],⟨areaIndex (2,3,7),true,(52949/500000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 157, 185, 51, 188, 13, 44],⟨areaIndex (0,3,8),true,(217081/1000000)⟩⟩, .regular ⟨.polynomial 53,[54, 153, 12, 166, 189, 14, 46],⟨areaIndex (0,4,8),true,(2717/25000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 154, 30, 40, 9, 159, 146],⟨areaIndex (2,5,8),true,(151033/1000000)⟩⟩, .regular ⟨.polynomial 21,[31, 151, 162, 5, 170, 154, 142],⟨areaIndex (3,7,8),true,(103971/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 191, 4],⟨areaIndex (0,2,3),true,(98579/250000)⟩⟩, .regular ⟨.polynomial 54,[3, 36, 156],⟨areaIndex (0,4,7),true,(342177/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(342177/1000000)⟩, ⟨areaIndex (0,2,3),true,(98579/250000)⟩, ⟨areaIndex (3,7,8),true,(103971/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(151033/1000000)⟩, ⟨areaIndex (0,4,8),true,(2717/25000)⟩, ⟨areaIndex (0,3,8),true,(217081/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(52949/500000)⟩, ⟨areaIndex (0,1,4),true,(33613/250000)⟩, ⟨areaIndex (2,7,8),true,(131467/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(133219/1000000)⟩, ⟨areaIndex (1,3,5),false,(393087/500000)⟩, ⟨areaIndex (2,5,7),true,(39619/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 63,[181, 9, 2],⟨areaIndex (1,3,8),true,(33019/100000)⟩⟩, .regular ⟨.polynomial 28,[7, 9, 3],⟨areaIndex (2,3,8),true,(42667/125000)⟩⟩,
   .regular ⟨.polynomial 29,[173, 10, 159],⟨areaIndex (2,4,7),true,(317467/1000000)⟩⟩, .regular ⟨.polynomial 55,[148, 111, 17],⟨areaIndex (2,4,7),false,(263111/500000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 112, 158],⟨areaIndex (2,8,9),true,(75993/200000)⟩⟩, .regular ⟨.polynomial 31,[24, 168, 163],⟨areaIndex (3,4,5),true,(34653/100000)⟩⟩,
   .regular ⟨.polynomial 32,[0],⟨areaIndex (2,3,5),false,(65347/100000)⟩⟩, .regular ⟨.polynomial 33,[41],⟨areaIndex (2,4,5),false,(148219/500000)⟩⟩,
   .regular ⟨.polynomial 33,[29],⟨areaIndex (2,3,4),false,(851809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[45, 15, 202, 21, 53, 12, 172],⟨areaIndex (5,7,8),true,(25361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[159, 29, 30, 9, 207, 27, 201],⟨areaIndex (0,5,8),true,(108881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[2, 50, 8, 17, 211, 44, 18],⟨areaIndex (0,1,7),true,(102113/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(102113/500000)⟩, ⟨areaIndex (0,5,8),true,(108881/1000000)⟩, ⟨areaIndex (5,7,8),true,(25361/250000)⟩,
   ⟨areaIndex (2,3,4),false,(851809/1000000)⟩, ⟨areaIndex (2,4,5),false,(148219/500000)⟩, ⟨areaIndex (2,3,5),false,(65347/100000)⟩,
   ⟨areaIndex (3,4,5),true,(34653/100000)⟩, ⟨areaIndex (2,8,9),true,(75993/200000)⟩, ⟨areaIndex (2,4,7),false,(263111/500000)⟩,
   ⟨areaIndex (2,4,7),true,(317467/1000000)⟩, ⟨areaIndex (2,3,8),true,(42667/125000)⟩, ⟨areaIndex (1,3,8),true,(33019/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 51, 9, 18, 3],⟨areaIndex (3,4,7),false,(107111/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[4, 32, 184, 11, 38, 48],⟨areaIndex (1,4,8),true,(99159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[10, 171, 22, 185, 48, 53],⟨areaIndex (3,4,8),true,(160707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[11, 172, 23, 186, 185, 29],⟨areaIndex (4,8,9),true,(1191/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[161, 0, 11, 187, 7, 189],⟨areaIndex (2,3,8),false,(59319/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[162, 1, 12, 188, 162],⟨areaIndex (2,8,9),false,(588227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 172, 126, 26, 52, 3, 183],⟨areaIndex (3,4,7),true,(207429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[1, 173, 127, 27, 189, 3],⟨areaIndex (4,7,9),true,(74539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[164, 178, 183, 5, 213, 20, 35],⟨areaIndex (0,7,8),true,(7393/50000)⟩⟩, .support 57 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [14, 37] ⟨areaIndex (0,2,3),false,(769929/1000000)⟩,
   .regular ⟨.polynomial 34,[24, 179],⟨areaIndex (1,3,4),true,(703821/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 180],⟨areaIndex (2,3,4),true,(703821/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(703821/1000000)⟩, ⟨areaIndex (1,3,4),true,(703821/1000000)⟩, ⟨areaIndex (0,2,3),false,(769929/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(7393/50000)⟩, ⟨areaIndex (4,7,9),true,(74539/500000)⟩, ⟨areaIndex (3,4,7),true,(207429/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(588227/1000000)⟩, ⟨areaIndex (2,3,8),false,(59319/100000)⟩, ⟨areaIndex (4,8,9),true,(1191/8000)⟩,
   ⟨areaIndex (3,4,8),true,(160707/1000000)⟩, ⟨areaIndex (1,4,8),true,(99159/1000000)⟩, ⟨areaIndex (3,4,7),false,(107111/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[12, 217, 205],⟨areaIndex (0,1,3),true,(195113/500000)⟩⟩, .regular ⟨.polynomial 58,[30, 29, 10],⟨areaIndex (0,3,4),true,(121617/250000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 35, 183],⟨areaIndex (1,4,7),true,(162689/500000)⟩⟩, .regular ⟨.polynomial 1,[172, 135, 7],⟨areaIndex (2,4,7),false,(262763/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 191, 186],⟨areaIndex (3,4,5),true,(346707/1000000)⟩⟩, .regular ⟨.polynomial 40,[187, 186, 19],⟨areaIndex (4,5,7),true,(71861/250000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 52, 227, 7, 40],⟨areaIndex (0,1,4),true,(18459/125000)⟩⟩, .regular ⟨.polynomial 59,[218, 52, 217, 7, 24],⟨areaIndex (1,2,4),true,(24251/200000)⟩⟩,
   .regular ⟨.polynomial 64,[49, 13, 225, 3, 182],⟨areaIndex (3,5,7),true,(95889/1000000)⟩⟩, .regular ⟨.polynomial 44,[182, 26, 220, 4, 9],⟨areaIndex (1,3,5),false,(156903/200000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 194, 199, 1, 21],⟨areaIndex (3,5,9),true,(96071/1000000)⟩⟩, .regular ⟨.polynomial 6,[4, 6, 226, 12, 185],⟨areaIndex (1,4,5),true,(137427/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(137427/1000000)⟩, ⟨areaIndex (3,5,9),true,(96071/1000000)⟩, ⟨areaIndex (1,3,5),false,(156903/200000)⟩,
   ⟨areaIndex (3,5,7),true,(95889/1000000)⟩, ⟨areaIndex (1,2,4),true,(24251/200000)⟩, ⟨areaIndex (0,1,4),true,(18459/125000)⟩,
   ⟨areaIndex (4,5,7),true,(71861/250000)⟩, ⟨areaIndex (3,4,5),true,(346707/1000000)⟩, ⟨areaIndex (2,4,7),false,(262763/500000)⟩,
   ⟨areaIndex (1,4,7),true,(162689/500000)⟩, ⟨areaIndex (0,3,4),true,(121617/250000)⟩, ⟨areaIndex (0,1,3),true,(195113/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 7,[49, 7, 227, 12, 186],⟨areaIndex (2,4,5),true,(78631/500000)⟩⟩, .regular ⟨.polynomial 66,[5, 22, 14, 208, 28],⟨areaIndex (1,4,8),true,(99719/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 195, 209, 19, 10],⟨areaIndex (3,4,8),true,(161259/1000000)⟩⟩, .regular ⟨.polynomial 9,[210, 19, 209, 196, 11],⟨areaIndex (4,8,9),true,(29839/200000)⟩⟩,
   .regular ⟨.polynomial 45,[234, 11, 231, 215, 32],⟨areaIndex (0,3,5),true,(239269/1000000)⟩⟩, .regular ⟨.polynomial 61,[235, 11, 232, 52, 33],⟨areaIndex (0,5,7),true,(6093/40000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 47, 199, 17, 4, 235, 192],⟨areaIndex (1,7,8),true,(13689/100000)⟩⟩, .regular ⟨.polynomial 68,[40, 48, 200, 44, 214, 236, 193],⟨areaIndex (2,7,8),true,(134579/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[45, 8, 20, 241, 18, 230, 10],⟨areaIndex (0,2,4),true,(3284/15625)⟩⟩, .regular ⟨.polynomial 13,[202, 218, 199, 21, 5, 51, 28],⟨areaIndex (4,7,9),true,(151559/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 43, 20, 231, 15, 52, 195],⟨areaIndex (0,2,7),true,(1033/5000)⟩⟩, .regular ⟨.polynomial 49,[18, 232, 11, 53, 229, 44, 196],⟨areaIndex (2,5,7),true,(19999/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(19999/100000)⟩, ⟨areaIndex (0,2,7),true,(1033/5000)⟩, ⟨areaIndex (4,7,9),true,(151559/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(3284/15625)⟩, ⟨areaIndex (2,7,8),true,(134579/1000000)⟩, ⟨areaIndex (1,7,8),true,(13689/100000)⟩,
   ⟨areaIndex (0,5,7),true,(6093/40000)⟩, ⟨areaIndex (0,3,5),true,(239269/1000000)⟩, ⟨areaIndex (4,8,9),true,(29839/200000)⟩,
   ⟨areaIndex (3,4,8),true,(161259/1000000)⟩, ⟨areaIndex (1,4,8),true,(99719/1000000)⟩, ⟨areaIndex (2,4,5),true,(78631/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 50,[195, 41, 16, 13, 232, 19, 218],⟨areaIndex (1,3,5),false,(778831/1000000)⟩⟩, .regular ⟨.polynomial 19,[17, 209, 219, 230, 233, 30, 196],⟨areaIndex (2,3,7),true,(2127/20000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 213, 241, 48, 244, 11, 42],⟨areaIndex (0,3,8),true,(111807/500000)⟩⟩, .regular ⟨.polynomial 53,[52, 209, 10, 222, 245, 12, 44],⟨areaIndex (0,4,8),true,(113119/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 210, 28, 41, 7, 215, 202],⟨areaIndex (2,5,8),true,(39127/250000)⟩⟩, .regular ⟨.polynomial 21,[29, 207, 218, 9, 226, 210, 198],⟨areaIndex (3,7,8),true,(26087/250000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 247, 4],⟨areaIndex (0,2,3),true,(8119/20000)⟩⟩, .regular ⟨.polynomial 54,[3, 34, 212],⟨areaIndex (0,4,7),true,(353979/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 12, 2],⟨areaIndex (2,3,8),true,(345277/1000000)⟩⟩, .regular ⟨.polynomial 29,[228, 13, 214],⟨areaIndex (2,4,7),true,(320579/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[203, 166, 12],⟨areaIndex (2,4,7),false,(104609/200000)⟩⟩, .regular ⟨.polynomial 30,[15, 167, 213],⟨areaIndex (2,8,9),true,(383077/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(383077/1000000)⟩, ⟨areaIndex (2,4,7),false,(104609/200000)⟩, ⟨areaIndex (2,4,7),true,(320579/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(345277/1000000)⟩, ⟨areaIndex (0,4,7),true,(353979/1000000)⟩, ⟨areaIndex (0,2,3),true,(8119/20000)⟩,
   ⟨areaIndex (3,7,8),true,(26087/250000)⟩, ⟨areaIndex (2,5,8),true,(39127/250000)⟩, ⟨areaIndex (0,4,8),true,(113119/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(111807/500000)⟩, ⟨areaIndex (2,3,7),true,(2127/20000)⟩, ⟨areaIndex (1,3,5),false,(778831/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[21, 223, 218],⟨areaIndex (3,4,5),true,(347259/1000000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (2,3,5),false,(652741/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[38],⟨areaIndex (2,4,5),false,(296179/1000000)⟩⟩, .regular ⟨.polynomial 33,[26],⟨areaIndex (2,3,4),false,(421369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[42, 14, 257, 17, 53, 11, 227],⟨areaIndex (5,7,8),true,(6429/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[1, 46, 7, 15, 265, 40, 34],⟨areaIndex (0,1,7),true,(53241/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 47, 8, 16, 2],⟨areaIndex (3,4,7),false,(415809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[3, 28, 238, 10, 35, 44],⟨areaIndex (1,4,8),true,(12609/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[9, 225, 24, 239, 44, 49],⟨areaIndex (3,4,8),true,(20253/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[10, 226, 25, 240, 239, 23],⟨areaIndex (4,8,9),true,(18793/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[215, 0, 10, 241, 6, 243],⟨areaIndex (2,3,8),false,(585271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[216, 1, 11, 242, 216],⟨areaIndex (2,8,9),false,(293379/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(293379/500000)⟩, ⟨areaIndex (2,3,8),false,(585271/1000000)⟩, ⟨areaIndex (4,8,9),true,(18793/125000)⟩,
   ⟨areaIndex (3,4,8),true,(20253/125000)⟩, ⟨areaIndex (1,4,8),true,(12609/125000)⟩, ⟨areaIndex (3,4,7),false,(415809/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(53241/250000)⟩, ⟨areaIndex (5,7,8),true,(6429/62500)⟩, ⟨areaIndex (2,3,4),false,(421369/500000)⟩,
   ⟨areaIndex (2,4,5),false,(296179/1000000)⟩, ⟨areaIndex (2,3,5),false,(652741/1000000)⟩, ⟨areaIndex (3,4,5),true,(347259/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 226, 180, 28, 48, 3, 237],⟨areaIndex (3,4,7),true,(104053/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[217, 231, 236, 4, 266, 17, 31],⟨areaIndex (0,7,8),true,(30203/200000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 231],⟨areaIndex (1,3,4),true,(352099/500000)⟩⟩, .regular ⟨.polynomial 35,[21, 232],⟨areaIndex (2,3,4),true,(352099/500000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 269, 257],⟨areaIndex (0,1,3),true,(99741/250000)⟩⟩, .regular ⟨.polynomial 58,[26, 25, 8],⟨areaIndex (0,3,4),true,(498757/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 35, 235],⟨areaIndex (1,4,7),true,(165381/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 242, 237],⟨areaIndex (3,4,5),true,(43503/125000)⟩⟩,
   .regular ⟨.polynomial 40,[238, 237, 15],⟨areaIndex (4,5,7),true,(9027/31250)⟩⟩, .regular ⟨.polynomial 41,[4, 45, 278, 6, 32],⟨areaIndex (0,1,4),true,(77243/500000)⟩⟩,
   .regular ⟨.polynomial 59,[269, 45, 268, 6, 20],⟨areaIndex (1,2,4),true,(122737/1000000)⟩⟩, .regular ⟨.polynomial 43,[233, 21, 28, 3, 7],⟨areaIndex (0,3,5),false,(586189/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(586189/1000000)⟩, ⟨areaIndex (1,2,4),true,(122737/1000000)⟩, ⟨areaIndex (0,1,4),true,(77243/500000)⟩,
   ⟨areaIndex (4,5,7),true,(9027/31250)⟩, ⟨areaIndex (3,4,5),true,(43503/125000)⟩, ⟨areaIndex (1,4,7),true,(165381/500000)⟩,
   ⟨areaIndex (0,3,4),true,(498757/1000000)⟩, ⟨areaIndex (0,1,3),true,(99741/250000)⟩, ⟨areaIndex (2,3,4),true,(352099/500000)⟩,
   ⟨areaIndex (1,3,4),true,(352099/500000)⟩, ⟨areaIndex (0,7,8),true,(30203/200000)⟩, ⟨areaIndex (3,4,7),true,(104053/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 64,[43, 11, 277, 4, 234],⟨areaIndex (3,5,7),true,(9679/100000)⟩⟩, .regular ⟨.polynomial 65,[5, 245, 250, 0, 18],⟨areaIndex (3,5,9),true,(99487/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 6, 277, 11, 236],⟨areaIndex (1,4,5),true,(140491/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 7, 278, 11, 237],⟨areaIndex (2,4,5),true,(40831/250000)⟩⟩,
   .regular ⟨.polynomial 7,[238, 25, 279, 12, 8],⟨areaIndex (0,2,4),false,(133553/250000)⟩⟩, .regular ⟨.polynomial 66,[6, 20, 14, 260, 25],⟨areaIndex (1,4,8),true,(25327/250000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 247, 261, 17, 31],⟨areaIndex (3,4,8),true,(40553/250000)⟩⟩, .regular ⟨.polynomial 45,[285, 11, 282, 266, 28],⟨areaIndex (0,3,5),true,(59973/250000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 29, 283, 267, 12],⟨areaIndex (0,2,5),false,(38771/100000)⟩⟩, .regular ⟨.polynomial 61,[287, 12, 284, 45, 30],⟨areaIndex (0,5,7),true,(153499/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 43, 251, 17, 4, 287, 244],⟨areaIndex (1,7,8),true,(17743/125000)⟩⟩, .regular ⟨.polynomial 68,[37, 44, 252, 40, 266, 288, 245],⟨areaIndex (2,7,8),true,(139117/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(139117/1000000)⟩, ⟨areaIndex (1,7,8),true,(17743/125000)⟩, ⟨areaIndex (0,5,7),true,(153499/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(38771/100000)⟩, ⟨areaIndex (0,3,5),true,(59973/250000)⟩, ⟨areaIndex (3,4,8),true,(40553/250000)⟩,
   ⟨areaIndex (1,4,8),true,(25327/250000)⟩, ⟨areaIndex (0,2,4),false,(133553/250000)⟩, ⟨areaIndex (2,4,5),true,(40831/250000)⟩,
   ⟨areaIndex (1,4,5),true,(140491/1000000)⟩, ⟨areaIndex (3,5,9),true,(99487/1000000)⟩, ⟨areaIndex (3,5,7),true,(9679/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 62,[41, 9, 20, 293, 18, 282, 47],⟨areaIndex (0,2,4),true,(27109/125000)⟩⟩, .regular ⟨.polynomial 13,[254, 270, 251, 21, 27, 47, 26],⟨areaIndex (4,7,9),true,(76997/500000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 40, 20, 283, 16, 48, 247],⟨areaIndex (0,2,7),true,(213253/1000000)⟩⟩, .regular ⟨.polynomial 49,[19, 284, 12, 49, 281, 41, 248],⟨areaIndex (2,5,7),true,(25251/125000)⟩⟩,
   .regular ⟨.polynomial 50,[247, 38, 17, 14, 284, 20, 270],⟨areaIndex (1,3,5),false,(388453/500000)⟩⟩, .regular ⟨.polynomial 19,[18, 261, 271, 282, 285, 28, 248],⟨areaIndex (2,3,7),true,(53287/500000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 265, 293, 45, 296, 11, 39],⟨areaIndex (0,3,8),true,(28431/125000)⟩⟩, .regular ⟨.polynomial 53,[48, 261, 11, 274, 297, 12, 41],⟨areaIndex (0,4,8),true,(14391/125000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 258, 269, 8, 277, 261, 249],⟨areaIndex (3,7,8),true,(104899/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 298, 3],⟨areaIndex (0,2,3),true,(412827/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 32, 263],⟨areaIndex (0,4,7),true,(359143/1000000)⟩⟩, .regular ⟨.polynomial 63,[288, 12, 2],⟨areaIndex (1,3,8),true,(339843/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(339843/1000000)⟩, ⟨areaIndex (0,4,7),true,(359143/1000000)⟩, ⟨areaIndex (0,2,3),true,(412827/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(104899/1000000)⟩, ⟨areaIndex (0,4,8),true,(14391/125000)⟩, ⟨areaIndex (0,3,8),true,(28431/125000)⟩,
   ⟨areaIndex (2,3,7),true,(53287/500000)⟩, ⟨areaIndex (1,3,5),false,(388453/500000)⟩, ⟨areaIndex (2,5,7),true,(25251/125000)⟩,
   ⟨areaIndex (0,2,7),true,(213253/1000000)⟩, ⟨areaIndex (4,7,9),true,(76997/500000)⟩, ⟨areaIndex (0,2,4),true,(27109/125000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 28,[6, 12, 3],⟨areaIndex (2,3,8),true,(35059/100000)⟩⟩, .regular ⟨.polynomial 29,[280, 13, 266],⟨areaIndex (2,4,7),true,(325117/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[255, 218, 12],⟨areaIndex (2,4,7),false,(52061/100000)⟩⟩, .regular ⟨.polynomial 30,[15, 219, 265],⟨areaIndex (2,8,9),true,(77523/200000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 275, 270],⟨areaIndex (3,4,5),true,(87053/250000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (2,3,5),false,(162947/250000)⟩⟩,
   .regular ⟨.polynomial 33,[38],⟨areaIndex (2,4,5),false,(147901/500000)⟩⟩, .regular ⟨.polynomial 33,[27],⟨areaIndex (2,3,4),false,(209169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[265, 25, 26, 8, 313, 24, 307],⟨areaIndex (0,5,8),true,(2741/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[1, 44, 7, 15, 317, 40, 35],⟨areaIndex (0,1,7),true,(219723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 45, 8, 16, 2],⟨areaIndex (3,4,7),false,(80997/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[3, 28, 290, 10, 36, 44],⟨areaIndex (1,4,8),true,(10207/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(10207/100000)⟩, ⟨areaIndex (3,4,7),false,(80997/200000)⟩, ⟨areaIndex (0,1,7),true,(219723/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2741/25000)⟩, ⟨areaIndex (2,3,4),false,(209169/250000)⟩, ⟨areaIndex (2,4,5),false,(147901/500000)⟩,
   ⟨areaIndex (2,3,5),false,(162947/250000)⟩, ⟨areaIndex (3,4,5),true,(87053/250000)⟩, ⟨areaIndex (2,8,9),true,(77523/200000)⟩,
   ⟨areaIndex (2,4,7),false,(52061/100000)⟩, ⟨areaIndex (2,4,7),true,(325117/1000000)⟩, ⟨areaIndex (2,3,8),true,(35059/100000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[6, 35, 20, 18, 31, 270, 311],⟨areaIndex (0,4,7),false,(324059/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[10, 278, 25, 292, 45, 48],⟨areaIndex (3,4,8),true,(16297/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[11, 279, 26, 293, 292, 24],⟨areaIndex (4,8,9),true,(75741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[268, 0, 11, 294, 7, 296],⟨areaIndex (2,3,8),false,(579839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[269, 1, 12, 295, 269],⟨areaIndex (2,8,9),false,(29281/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 279, 233, 29, 49, 3, 290],⟨areaIndex (3,4,7),true,(652/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[270, 284, 289, 4, 319, 19, 32],⟨areaIndex (0,7,8),true,(152261/1000000)⟩⟩, .support 57 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [13, 34] ⟨areaIndex (0,2,3),false,(378883/500000)⟩,
   .regular ⟨.polynomial 34,[23, 285],⟨areaIndex (1,3,4),true,(704749/1000000)⟩⟩, .regular ⟨.polynomial 35,[24, 286],⟨areaIndex (2,3,4),true,(704749/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 323, 311],⟨areaIndex (0,1,3),true,(405723/1000000)⟩⟩, .regular ⟨.polynomial 58,[28, 27, 9],⟨areaIndex (0,3,4),true,(252773/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(252773/500000)⟩, ⟨areaIndex (0,1,3),true,(405723/1000000)⟩, ⟨areaIndex (2,3,4),true,(704749/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(704749/1000000)⟩, ⟨areaIndex (0,2,3),false,(378883/500000)⟩, ⟨areaIndex (0,7,8),true,(152261/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(652/3125)⟩, ⟨areaIndex (2,8,9),false,(29281/50000)⟩, ⟨areaIndex (2,3,8),false,(579839/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(75741/500000)⟩, ⟨areaIndex (3,4,8),true,(16297/100000)⟩, ⟨areaIndex (0,4,7),false,(324059/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 38,[12, 37, 289],⟨areaIndex (1,4,7),true,(168507/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 296, 291],⟨areaIndex (3,4,5),true,(34897/100000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 47, 331, 5, 33],⟨areaIndex (0,1,4),true,(15773/100000)⟩⟩, .regular ⟨.polynomial 59,[322, 47, 321, 5, 21],⟨areaIndex (1,2,4),true,(6193/50000)⟩⟩,
   .regular ⟨.polynomial 43,[286, 22, 30, 2, 6],⟨areaIndex (0,3,5),false,(72579/125000)⟩⟩, .regular ⟨.polynomial 64,[45, 11, 330, 3, 287],⟨areaIndex (3,5,7),true,(97197/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[6, 298, 331, 303, 19],⟨areaIndex (0,3,9),true,(17181/125000)⟩⟩, .regular ⟨.polynomial 65,[5, 299, 304, 1, 20],⟨areaIndex (3,5,9),true,(12807/125000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 6, 331, 11, 290],⟨areaIndex (1,4,5),true,(71029/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 7, 332, 11, 291],⟨areaIndex (2,4,5),true,(41593/250000)⟩⟩,
   .regular ⟨.polynomial 7,[292, 27, 333, 12, 8],⟨areaIndex (0,2,4),false,(5317/10000)⟩⟩, .regular ⟨.polynomial 66,[7, 21, 14, 314, 27],⟨areaIndex (1,4,8),true,(102461/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(102461/1000000)⟩, ⟨areaIndex (0,2,4),false,(5317/10000)⟩, ⟨areaIndex (2,4,5),true,(41593/250000)⟩,
   ⟨areaIndex (1,4,5),true,(71029/500000)⟩, ⟨areaIndex (3,5,9),true,(12807/125000)⟩, ⟨areaIndex (0,3,9),true,(17181/125000)⟩,
   ⟨areaIndex (3,5,7),true,(97197/1000000)⟩, ⟨areaIndex (0,3,5),false,(72579/125000)⟩, ⟨areaIndex (1,2,4),true,(6193/50000)⟩,
   ⟨areaIndex (0,1,4),true,(15773/100000)⟩, ⟨areaIndex (3,4,5),true,(34897/100000)⟩, ⟨areaIndex (1,4,7),true,(168507/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 8,[14, 301, 315, 18, 33],⟨areaIndex (3,4,8),true,(40791/250000)⟩⟩, .regular ⟨.polynomial 45,[339, 11, 336, 320, 30],⟨areaIndex (0,3,5),true,(48099/200000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 31, 337, 321, 12],⟨areaIndex (0,2,5),false,(76263/200000)⟩⟩, .regular ⟨.polynomial 67,[14, 44, 304, 16, 3, 340, 297],⟨areaIndex (1,7,8),true,(7299/50000)⟩⟩,
   .regular ⟨.polynomial 68,[38, 45, 305, 42, 319, 341, 298],⟨areaIndex (2,7,8),true,(71267/500000)⟩⟩, .regular ⟨.polynomial 62,[43, 8, 19, 346, 17, 335, 48],⟨areaIndex (0,2,4),true,(55091/250000)⟩⟩,
   .regular ⟨.polynomial 13,[307, 323, 304, 20, 27, 48, 26],⟨areaIndex (4,7,9),true,(9737/62500)⟩⟩, .regular ⟨.polynomial 48,[20, 41, 19, 336, 16, 49, 300],⟨areaIndex (0,2,7),true,(109433/500000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 337, 11, 50, 334, 42, 301],⟨areaIndex (2,5,7),true,(204439/1000000)⟩⟩, .regular ⟨.polynomial 50,[300, 39, 17, 13, 337, 19, 323],⟨areaIndex (1,3,5),false,(774861/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[18, 314, 324, 335, 338, 28, 301],⟨areaIndex (2,3,7),true,(106747/1000000)⟩⟩, .regular ⟨.polynomial 52,[5, 318, 346, 46, 349, 10, 40],⟨areaIndex (0,3,8),true,(115403/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(115403/500000)⟩, ⟨areaIndex (2,3,7),true,(106747/1000000)⟩, ⟨areaIndex (1,3,5),false,(774861/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(204439/1000000)⟩, ⟨areaIndex (0,2,7),true,(109433/500000)⟩, ⟨areaIndex (4,7,9),true,(9737/62500)⟩,
   ⟨areaIndex (0,2,4),true,(55091/250000)⟩, ⟨areaIndex (2,7,8),true,(71267/500000)⟩, ⟨areaIndex (1,7,8),true,(7299/50000)⟩,
   ⟨areaIndex (0,2,5),false,(76263/200000)⟩, ⟨areaIndex (0,3,5),true,(48099/200000)⟩, ⟨areaIndex (3,4,8),true,(40791/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[50, 314, 10, 327, 350, 11, 42],⟨areaIndex (0,4,8),true,(116499/1000000)⟩⟩, .regular ⟨.polynomial 20,[51, 315, 27, 40, 7, 320, 307],⟨areaIndex (2,5,8),true,(160401/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 312, 323, 9, 331, 315, 303],⟨areaIndex (3,7,8),true,(1646/15625)⟩⟩, .regular ⟨.polynomial 24,[7, 352, 4],⟨areaIndex (0,2,3),true,(418613/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[341, 12, 1],⟨areaIndex (1,3,8),true,(86081/250000)⟩⟩, .regular ⟨.polynomial 28,[6, 12, 2],⟨areaIndex (2,3,8),true,(2837/8000)⟩⟩,
   .regular ⟨.polynomial 29,[333, 13, 319],⟨areaIndex (2,4,7),true,(164267/500000)⟩⟩, .regular ⟨.polynomial 30,[14, 271, 317],⟨areaIndex (2,8,9),true,(48879/125000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 327, 322],⟨areaIndex (3,4,5),true,(87291/250000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (2,3,5),false,(162709/250000)⟩⟩,
   .regular ⟨.polynomial 33,[36],⟨areaIndex (2,4,5),false,(295251/1000000)⟩⟩, .regular ⟨.polynomial 33,[25],⟨areaIndex (2,3,4),false,(208407/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(208407/250000)⟩, ⟨areaIndex (2,4,5),false,(295251/1000000)⟩, ⟨areaIndex (2,3,5),false,(162709/250000)⟩,
   ⟨areaIndex (3,4,5),true,(87291/250000)⟩, ⟨areaIndex (2,8,9),true,(48879/125000)⟩, ⟨areaIndex (2,4,7),true,(164267/500000)⟩,
   ⟨areaIndex (2,3,8),true,(2837/8000)⟩, ⟨areaIndex (1,3,8),true,(86081/250000)⟩, ⟨areaIndex (0,2,3),true,(418613/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1646/15625)⟩, ⟨areaIndex (2,5,8),true,(160401/1000000)⟩, ⟨areaIndex (0,4,8),true,(116499/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[40, 13, 361, 16, 51, 10, 331],⟨areaIndex (5,7,8),true,(1619/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[48, 326, 42, 12, 30, 334, 329],⟨areaIndex (3,8,9),true,(99377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[319, 25, 26, 9, 367, 24, 361],⟨areaIndex (0,5,8),true,(54949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 45, 8, 16, 371, 40, 36],⟨areaIndex (0,1,7),true,(224533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 46, 9, 17, 358, 354, 31],⟨areaIndex (1,5,7),true,(113281/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[5, 47, 10, 18, 5],⟨areaIndex (2,4,7),false,(518241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[6, 48, 11, 19, 6],⟨areaIndex (3,4,7),false,(398347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[7, 30, 346, 13, 39, 46],⟨areaIndex (1,4,8),true,(20573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[10, 38, 23, 21, 33, 326, 367],⟨areaIndex (0,4,7),false,(647003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[3, 334, 28, 348, 47, 51],⟨areaIndex (3,4,8),true,(16391/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[4, 335, 29, 349, 348, 27],⟨areaIndex (4,8,9),true,(152497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[324, 0, 15, 350, 11, 352],⟨areaIndex (2,3,8),false,(576669/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(576669/1000000)⟩, ⟨areaIndex (4,8,9),true,(152497/1000000)⟩, ⟨areaIndex (3,4,8),true,(16391/100000)⟩,
   ⟨areaIndex (0,4,7),false,(647003/1000000)⟩, ⟨areaIndex (1,4,8),true,(20573/200000)⟩, ⟨areaIndex (3,4,7),false,(398347/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(518241/1000000)⟩, ⟨areaIndex (1,5,7),true,(113281/500000)⟩, ⟨areaIndex (0,1,7),true,(224533/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(54949/500000)⟩, ⟨areaIndex (3,8,9),true,(99377/1000000)⟩, ⟨areaIndex (5,7,8),true,(1619/15625)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[325, 1, 16, 351, 325],⟨areaIndex (2,8,9),false,(116921/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 335, 289, 32, 51, 3, 346],⟨areaIndex (3,4,7),true,(209179/1000000)⟩⟩,
   .support 57 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [16, 35] ⟨areaIndex (0,2,3),false,(150927/200000)⟩, .regular ⟨.polynomial 34,[24, 340],⟨areaIndex (1,3,4),true,(352597/500000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 341],⟨areaIndex (2,3,4),true,(352597/500000)⟩⟩, .regular ⟨.polynomial 36,[13, 378, 366],⟨areaIndex (0,1,3),true,(410533/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[30, 29, 8],⟨areaIndex (0,3,4),true,(102243/200000)⟩⟩, .regular ⟨.polynomial 70,[336, 368, 5],⟨areaIndex (1,4,7),false,(296063/500000)⟩⟩,
   .regular ⟨.polynomial 71,[369, 15, 50],⟨areaIndex (1,3,5),true,(416759/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 41, 346],⟨areaIndex (1,4,7),true,(68369/200000)⟩⟩,
   .regular ⟨.polynomial 72,[22, 35, 8],⟨areaIndex (2,4,7),false,(258851/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 354, 349],⟨areaIndex (3,4,5),true,(34991/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(34991/100000)⟩, ⟨areaIndex (2,4,7),false,(258851/500000)⟩, ⟨areaIndex (1,4,7),true,(68369/200000)⟩,
   ⟨areaIndex (1,3,5),true,(416759/1000000)⟩, ⟨areaIndex (1,4,7),false,(296063/500000)⟩, ⟨areaIndex (0,3,4),true,(102243/200000)⟩,
   ⟨areaIndex (0,1,3),true,(410533/1000000)⟩, ⟨areaIndex (2,3,4),true,(352597/500000)⟩, ⟨areaIndex (1,3,4),true,(352597/500000)⟩,
   ⟨areaIndex (0,2,3),false,(150927/200000)⟩, ⟨areaIndex (3,4,7),true,(209179/1000000)⟩, ⟨areaIndex (2,8,9),false,(116921/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[350, 349, 23],⟨areaIndex (4,5,7),true,(18101/62500)⟩⟩, .regular ⟨.polynomial 41,[7, 52, 390, 9, 39],⟨areaIndex (0,1,4),true,(79951/500000)⟩⟩,
   .regular ⟨.polynomial 59,[381, 52, 380, 9, 28],⟨areaIndex (1,2,4),true,(6227/50000)⟩⟩, .regular ⟨.polynomial 43,[345, 29, 35, 3, 10],⟨areaIndex (0,3,5),false,(575699/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[50, 14, 389, 4, 346],⟨areaIndex (3,5,7),true,(97601/1000000)⟩⟩, .regular ⟨.polynomial 69,[10, 357, 390, 362, 22],⟨areaIndex (0,3,9),true,(70531/500000)⟩⟩,
   .regular ⟨.polynomial 65,[6, 358, 363, 1, 23],⟨areaIndex (3,5,9),true,(52239/500000)⟩⟩, .regular ⟨.polynomial 6,[5, 7, 390, 15, 349],⟨areaIndex (1,4,5),true,(17897/125000)⟩⟩,
   .regular ⟨.polynomial 7,[50, 8, 391, 15, 350],⟨areaIndex (2,4,5),true,(1681/10000)⟩⟩, .regular ⟨.polynomial 7,[351, 34, 392, 16, 9],⟨areaIndex (0,2,4),false,(33051/62500)⟩⟩,
   .regular ⟨.polynomial 66,[7, 24, 18, 373, 34],⟨areaIndex (1,4,8),true,(103159/1000000)⟩⟩, .regular ⟨.polynomial 73,[15, 36, 3, 40, 10],⟨areaIndex (1,2,4),false,(27577/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(27577/62500)⟩, ⟨areaIndex (1,4,8),true,(103159/1000000)⟩, ⟨areaIndex (0,2,4),false,(33051/62500)⟩,
   ⟨areaIndex (2,4,5),true,(1681/10000)⟩, ⟨areaIndex (1,4,5),true,(17897/125000)⟩, ⟨areaIndex (3,5,9),true,(52239/500000)⟩,
   ⟨areaIndex (0,3,9),true,(70531/500000)⟩, ⟨areaIndex (3,5,7),true,(97601/1000000)⟩, ⟨areaIndex (0,3,5),false,(575699/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(6227/50000)⟩, ⟨areaIndex (0,1,4),true,(79951/500000)⟩, ⟨areaIndex (4,5,7),true,(18101/62500)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 8,[19, 361, 375, 22, 13],⟨areaIndex (3,4,8),true,(164257/1000000)⟩⟩, .regular ⟨.polynomial 9,[376, 54, 375, 362, 14],⟨areaIndex (4,8,9),true,(9541/62500)⟩⟩,
   .regular ⟨.polynomial 45,[400, 14, 397, 381, 39],⟨areaIndex (0,3,5),true,(6031/25000)⟩⟩, .regular ⟨.polynomial 45,[11, 40, 398, 382, 15],⟨areaIndex (0,2,5),false,(187607/500000)⟩⟩,
   .regular ⟨.polynomial 67,[18, 52, 365, 22, 5, 401, 358],⟨areaIndex (1,7,8),true,(14923/100000)⟩⟩, .regular ⟨.polynomial 68,[46, 53, 366, 49, 380, 402, 359],⟨areaIndex (2,7,8),true,(145383/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[50, 10, 25, 407, 23, 396, 56],⟨areaIndex (0,2,4),true,(44669/200000)⟩⟩, .regular ⟨.polynomial 13,[368, 384, 365, 26, 5, 56, 31],⟨areaIndex (4,7,9),true,(156983/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[375, 382, 42, 11, 13, 383, 44],⟨areaIndex (5,8,9),true,(109117/1000000)⟩⟩, .regular ⟨.polynomial 48,[27, 50, 26, 398, 19, 58, 362],⟨areaIndex (0,2,7),true,(111531/500000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 399, 14, 59, 25, 51, 363],⟨areaIndex (2,5,7),true,(206579/1000000)⟩⟩, .regular ⟨.polynomial 50,[362, 49, 20, 16, 399, 23, 385],⟨areaIndex (1,3,5),false,(154609/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(154609/200000)⟩, ⟨areaIndex (2,5,7),true,(206579/1000000)⟩, ⟨areaIndex (0,2,7),true,(111531/500000)⟩,
   ⟨areaIndex (5,8,9),true,(109117/1000000)⟩, ⟨areaIndex (4,7,9),true,(156983/1000000)⟩, ⟨areaIndex (0,2,4),true,(44669/200000)⟩,
   ⟨areaIndex (2,7,8),true,(145383/1000000)⟩, ⟨areaIndex (1,7,8),true,(14923/100000)⟩, ⟨areaIndex (0,2,5),false,(187607/500000)⟩,
   ⟨areaIndex (0,3,5),true,(6031/25000)⟩, ⟨areaIndex (4,8,9),true,(9541/62500)⟩, ⟨areaIndex (3,4,8),true,(164257/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 19,[21, 376, 386, 397, 400, 34, 363],⟨areaIndex (2,3,7),true,(106873/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 380, 408, 55, 411, 12, 50],⟨areaIndex (0,3,8),true,(233791/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[58, 376, 11, 389, 412, 13, 52],⟨areaIndex (0,4,8),true,(117759/1000000)⟩⟩, .regular ⟨.polynomial 20,[59, 377, 34, 48, 8, 382, 369],⟨areaIndex (2,5,8),true,(80817/500000)⟩⟩,
   .regular ⟨.polynomial 75,[9, 51, 411, 10, 414, 377, 53],⟨areaIndex (0,7,8),true,(38367/250000)⟩⟩, .regular ⟨.polynomial 21,[36, 375, 386, 11, 394, 378, 366],⟨areaIndex (3,7,8),true,(105713/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[11, 9, 413, 58, 416, 16, 55],⟨areaIndex (0,8,9),true,(63449/250000)⟩⟩, .regular ⟨.polynomial 24,[9, 416, 6],⟨areaIndex (0,2,3),true,(84587/200000)⟩⟩,
   .regular ⟨.polynomial 77,[405, 51, 27],⟨areaIndex (1,3,5),true,(417163/1000000)⟩⟩, .regular ⟨.polynomial 63,[406, 16, 3],⟨areaIndex (1,3,8),true,(347943/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 16, 4],⟨areaIndex (2,3,8),true,(357969/1000000)⟩⟩, .regular ⟨.polynomial 29,[398, 17, 384],⟨areaIndex (2,4,7),true,(331383/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(331383/1000000)⟩, ⟨areaIndex (2,3,8),true,(357969/1000000)⟩, ⟨areaIndex (1,3,8),true,(347943/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(417163/1000000)⟩, ⟨areaIndex (0,2,3),true,(84587/200000)⟩, ⟨areaIndex (0,8,9),true,(63449/250000)⟩,
   ⟨areaIndex (3,7,8),true,(105713/1000000)⟩, ⟨areaIndex (0,7,8),true,(38367/250000)⟩, ⟨areaIndex (2,5,8),true,(80817/500000)⟩,
   ⟨areaIndex (0,4,8),true,(117759/1000000)⟩, ⟨areaIndex (0,3,8),true,(233791/1000000)⟩, ⟨areaIndex (2,3,7),true,(106873/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 30,[18, 336, 382],⟨areaIndex (2,8,9),true,(393881/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 392, 387],⟨areaIndex (3,4,5),true,(350257/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0],⟨areaIndex (2,3,5),false,(649743/1000000)⟩⟩, .regular ⟨.polynomial 33,[46],⟨areaIndex (2,4,5),false,(147403/500000)⟩⟩,
   .regular ⟨.polynomial 33,[31],⟨areaIndex (2,3,4),false,(8319/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[50, 16, 426, 19, 62, 13, 396],⟨areaIndex (5,7,8),true,(103851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[57, 391, 13, 15, 36, 399, 394],⟨areaIndex (3,8,9),true,(24977/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[384, 30, 32, 9, 432, 28, 426],⟨areaIndex (0,5,8),true,(110099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 54, 8, 19, 436, 50, 42],⟨areaIndex (0,1,7),true,(114041/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 55, 9, 20, 423, 12, 37],⟨areaIndex (1,5,7),true,(114287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[5, 56, 10, 21, 5],⟨areaIndex (2,4,7),false,(64481/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[6, 57, 11, 22, 6],⟨areaIndex (3,4,7),false,(98411/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(98411/250000)⟩, ⟨areaIndex (2,4,7),false,(64481/125000)⟩, ⟨areaIndex (1,5,7),true,(114287/500000)⟩,
   ⟨areaIndex (0,1,7),true,(114041/500000)⟩, ⟨areaIndex (0,5,8),true,(110099/1000000)⟩, ⟨areaIndex (3,8,9),true,(24977/250000)⟩,
   ⟨areaIndex (5,7,8),true,(103851/1000000)⟩, ⟨areaIndex (2,3,4),false,(8319/10000)⟩, ⟨areaIndex (2,4,5),false,(147403/500000)⟩,
   ⟨areaIndex (2,3,5),false,(649743/1000000)⟩, ⟨areaIndex (3,4,5),true,(350257/1000000)⟩, ⟨areaIndex (2,8,9),true,(393881/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[7, 35, 411, 13, 45, 56],⟨areaIndex (1,4,8),true,(4137/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[10, 44, 26, 24, 39, 391, 432],⟨areaIndex (0,4,7),false,(12917/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[3, 399, 32, 413, 57, 60],⟨areaIndex (3,4,8),true,(10303/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[4, 400, 33, 414, 413, 31],⟨areaIndex (4,8,9),true,(7671/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[389, 0, 15, 415, 389],⟨areaIndex (2,8,9),false,(291841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 399, 353, 35, 60, 2, 410],⟨areaIndex (3,4,7),true,(209683/1000000)⟩⟩,
   .support 57 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [15, 38] ⟨areaIndex (0,2,3),false,(15029/20000)⟩, .regular ⟨.polynomial 34,[25, 404],⟨areaIndex (1,3,4),true,(705563/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[26, 405],⟨areaIndex (2,3,4),true,(705563/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 442, 430],⟨areaIndex (0,1,3),true,(207041/500000)⟩⟩,
   .regular ⟨.polynomial 58,[32, 31, 7],⟨areaIndex (0,3,4),true,(258199/500000)⟩⟩, .regular ⟨.polynomial 78,[32, 28, 7],⟨areaIndex (0,4,9),true,(20999/40000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(20999/40000)⟩, ⟨areaIndex (0,3,4),true,(258199/500000)⟩, ⟨areaIndex (0,1,3),true,(207041/500000)⟩,
   ⟨areaIndex (2,3,4),true,(705563/1000000)⟩, ⟨areaIndex (1,3,4),true,(705563/1000000)⟩, ⟨areaIndex (0,2,3),false,(15029/20000)⟩,
   ⟨areaIndex (3,4,7),true,(209683/1000000)⟩, ⟨areaIndex (2,8,9),false,(291841/500000)⟩, ⟨areaIndex (4,8,9),true,(7671/50000)⟩,
   ⟨areaIndex (3,4,8),true,(10303/62500)⟩, ⟨areaIndex (0,4,7),false,(12917/20000)⟩, ⟨areaIndex (1,4,8),true,(4137/40000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 70,[401, 433, 6],⟨areaIndex (1,4,7),false,(295811/500000)⟩⟩, .regular ⟨.polynomial 71,[434, 15, 56],⟨areaIndex (1,3,5),true,(16767/40000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 45, 411],⟨areaIndex (1,4,7),true,(69131/200000)⟩⟩, .regular ⟨.polynomial 72,[22, 38, 9],⟨areaIndex (2,4,7),false,(32209/62500)⟩⟩,
   .regular ⟨.polynomial 0,[23, 427, 13],⟨areaIndex (2,3,8),false,(143513/250000)⟩⟩, .regular ⟨.polynomial 39,[14, 420, 415],⟨areaIndex (3,4,5),true,(5482/15625)⟩⟩,
   .regular ⟨.polynomial 40,[416, 415, 24],⟨areaIndex (4,5,7),true,(289851/1000000)⟩⟩, .regular ⟨.polynomial 79,[459, 436, 65, 443, 55],⟨areaIndex (0,1,9),true,(179979/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 60, 457, 12, 44],⟨areaIndex (0,1,4),true,(161573/1000000)⟩⟩, .regular ⟨.polynomial 59,[448, 60, 447, 12, 30],⟨areaIndex (1,2,4),true,(2501/20000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 435, 446, 13, 407],⟨areaIndex (1,2,3),true,(93057/1000000)⟩⟩, .regular ⟨.polynomial 43,[413, 32, 39, 5, 14],⟨areaIndex (0,3,5),false,(571377/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(571377/1000000)⟩, ⟨areaIndex (1,2,3),true,(93057/1000000)⟩, ⟨areaIndex (1,2,4),true,(2501/20000)⟩,
   ⟨areaIndex (0,1,4),true,(161573/1000000)⟩, ⟨areaIndex (0,1,9),true,(179979/1000000)⟩, ⟨areaIndex (4,5,7),true,(289851/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(5482/15625)⟩, ⟨areaIndex (2,3,8),false,(143513/250000)⟩, ⟨areaIndex (2,4,7),false,(32209/62500)⟩,
   ⟨areaIndex (1,4,7),true,(69131/200000)⟩, ⟨areaIndex (1,3,5),true,(16767/40000)⟩, ⟨areaIndex (1,4,7),false,(295811/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 64,[57, 18, 457, 6, 414],⟨areaIndex (3,5,7),true,(98031/1000000)⟩⟩, .regular ⟨.polynomial 69,[14, 425, 458, 430, 25],⟨areaIndex (0,3,9),true,(35993/250000)⟩⟩,
   .regular ⟨.polynomial 65,[8, 426, 431, 1, 26],⟨areaIndex (3,5,9),true,(106049/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 9, 458, 19, 417],⟨areaIndex (1,4,5),true,(36021/250000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 10, 459, 19, 418],⟨areaIndex (2,4,5),true,(10601/62500)⟩⟩, .regular ⟨.polynomial 7,[419, 37, 460, 20, 11],⟨areaIndex (0,2,4),false,(131557/250000)⟩⟩,
   .regular ⟨.polynomial 66,[8, 27, 22, 441, 37],⟨areaIndex (1,4,8),true,(12957/125000)⟩⟩, .regular ⟨.polynomial 73,[18, 39, 3, 43, 12],⟨areaIndex (1,2,4),false,(437007/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 429, 443, 26, 16],⟨areaIndex (3,4,8),true,(165167/1000000)⟩⟩, .regular ⟨.polynomial 9,[444, 61, 443, 430, 17],⟨areaIndex (4,8,9),true,(15357/100000)⟩⟩,
   .regular ⟨.polynomial 45,[468, 16, 465, 449, 42],⟨areaIndex (0,3,5),true,(2419/10000)⟩⟩, .regular ⟨.polynomial 45,[11, 43, 466, 450, 17],⟨areaIndex (0,2,5),false,(369849/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,5),false,(369849/1000000)⟩, ⟨areaIndex (0,3,5),true,(2419/10000)⟩, ⟨areaIndex (4,8,9),true,(15357/100000)⟩,
   ⟨areaIndex (3,4,8),true,(165167/1000000)⟩, ⟨areaIndex (1,2,4),false,(437007/1000000)⟩, ⟨areaIndex (1,4,8),true,(12957/125000)⟩,
   ⟨areaIndex (0,2,4),false,(131557/250000)⟩, ⟨areaIndex (2,4,5),true,(10601/62500)⟩, ⟨areaIndex (1,4,5),true,(36021/250000)⟩,
   ⟨areaIndex (3,5,9),true,(106049/1000000)⟩, ⟨areaIndex (0,3,9),true,(35993/250000)⟩, ⟨areaIndex (3,5,7),true,(98031/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 81,[16, 446, 24, 460, 423],⟨areaIndex (0,2,9),true,(9713/50000)⟩⟩, .regular ⟨.polynomial 67,[22, 59, 434, 27, 6, 470, 427],⟨areaIndex (1,7,8),true,(6077/40000)⟩⟩,
   .regular ⟨.polynomial 68,[50, 60, 435, 54, 449, 471, 428],⟨areaIndex (2,7,8),true,(147797/1000000)⟩⟩, .regular ⟨.polynomial 62,[55, 11, 30, 476, 28, 465, 63],⟨areaIndex (0,2,4),true,(112917/500000)⟩⟩,
   .regular ⟨.polynomial 82,[450, 477, 28, 466, 3, 12, 10],⟨areaIndex (1,5,9),true,(134309/500000)⟩⟩, .regular ⟨.polynomial 13,[438, 454, 435, 32, 7, 64, 24],⟨areaIndex (4,7,9),true,(78981/500000)⟩⟩,
   .regular ⟨.polynomial 74,[445, 452, 47, 13, 15, 453, 49],⟨areaIndex (5,8,9),true,(109809/1000000)⟩⟩, .regular ⟨.polynomial 48,[33, 55, 32, 468, 22, 66, 432],⟨areaIndex (0,2,7),true,(113223/500000)⟩⟩,
   .regular ⟨.polynomial 49,[26, 469, 16, 67, 30, 56, 433],⟨areaIndex (2,5,7),true,(52257/250000)⟩⟩, .regular ⟨.polynomial 50,[432, 54, 23, 18, 469, 27, 455],⟨areaIndex (1,3,5),false,(771151/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 446, 456, 467, 470, 40, 433],⟨areaIndex (2,3,7),true,(106979/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 450, 478, 60, 481, 14, 55],⟨areaIndex (0,3,8),true,(236271/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(236271/1000000)⟩, ⟨areaIndex (2,3,7),true,(106979/1000000)⟩, ⟨areaIndex (1,3,5),false,(771151/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(52257/250000)⟩, ⟨areaIndex (0,2,7),true,(113223/500000)⟩, ⟨areaIndex (5,8,9),true,(109809/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(78981/500000)⟩, ⟨areaIndex (1,5,9),true,(134309/500000)⟩, ⟨areaIndex (0,2,4),true,(112917/500000)⟩,
   ⟨areaIndex (2,7,8),true,(147797/1000000)⟩, ⟨areaIndex (1,7,8),true,(6077/40000)⟩, ⟨areaIndex (0,2,9),true,(9713/50000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 53,[64, 446, 13, 459, 482, 15, 57],⟨areaIndex (0,4,8),true,(118801/1000000)⟩⟩, .regular ⟨.polynomial 20,[65, 447, 40, 53, 9, 452, 439],⟨areaIndex (2,5,8),true,(32519/200000)⟩⟩,
   .regular ⟨.polynomial 75,[10, 56, 481, 11, 484, 447, 58],⟨areaIndex (0,7,8),true,(38879/250000)⟩⟩, .regular ⟨.polynomial 21,[42, 445, 456, 12, 464, 448, 436],⟨areaIndex (3,7,8),true,(13253/125000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 485, 5],⟨areaIndex (0,2,3),true,(17057/40000)⟩⟩, .regular ⟨.polynomial 77,[474, 55, 28],⟨areaIndex (1,3,5),true,(83921/200000)⟩⟩,
   .regular ⟨.polynomial 63,[475, 16, 2],⟨areaIndex (1,3,8),true,(350949/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 16, 3],⟨areaIndex (2,3,8),true,(451/1250)⟩⟩,
   .regular ⟨.polynomial 29,[467, 17, 453],⟨areaIndex (2,4,7),true,(333797/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 405, 451],⟨areaIndex (2,8,9),true,(79259/200000)⟩⟩,
   .regular ⟨.polynomial 31,[25, 461, 456],⟨areaIndex (3,4,5),true,(351167/1000000)⟩⟩, .regular ⟨.polynomial 83,[36],⟨areaIndex (1,2,5),true,(93057/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(93057/1000000)⟩, ⟨areaIndex (3,4,5),true,(351167/1000000)⟩, ⟨areaIndex (2,8,9),true,(79259/200000)⟩,
   ⟨areaIndex (2,4,7),true,(333797/1000000)⟩, ⟨areaIndex (2,3,8),true,(451/1250)⟩, ⟨areaIndex (1,3,8),true,(350949/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(83921/200000)⟩, ⟨areaIndex (0,2,3),true,(17057/40000)⟩, ⟨areaIndex (3,7,8),true,(13253/125000)⟩,
   ⟨areaIndex (0,7,8),true,(38879/250000)⟩, ⟨areaIndex (2,5,8),true,(32519/200000)⟩, ⟨areaIndex (0,4,8),true,(118801/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 32,[1],⟨areaIndex (2,3,5),false,(648833/1000000)⟩⟩, .regular ⟨.polynomial 33,[52],⟨areaIndex (2,4,5),false,(294437/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[33],⟨areaIndex (2,3,4),false,(51899/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[56, 16, 496, 19, 67, 13, 466],⟨areaIndex (5,7,8),true,(104047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[62, 461, 13, 15, 38, 469, 464],⟨areaIndex (3,8,9),true,(100339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[454, 32, 34, 10, 502, 30, 496],⟨areaIndex (0,5,8),true,(55129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 60, 9, 19, 506, 56, 45],⟨areaIndex (0,1,7),true,(115451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 61, 10, 20, 7, 13, 39],⟨areaIndex (1,5,7),true,(14431/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[5, 62, 11, 21, 5],⟨areaIndex (2,4,7),false,(256861/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[6, 63, 12, 22, 6],⟨areaIndex (3,4,7),false,(48701/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[7, 37, 481, 14, 48, 62],⟨areaIndex (1,4,8),true,(103893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[10, 46, 26, 24, 41, 461, 502],⟨areaIndex (0,4,7),false,(80601/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(80601/125000)⟩, ⟨areaIndex (1,4,8),true,(103893/1000000)⟩, ⟨areaIndex (3,4,7),false,(48701/125000)⟩,
   ⟨areaIndex (2,4,7),false,(256861/500000)⟩, ⟨areaIndex (1,5,7),true,(14431/62500)⟩, ⟨areaIndex (0,1,7),true,(115451/500000)⟩,
   ⟨areaIndex (0,5,8),true,(55129/500000)⟩, ⟨areaIndex (3,8,9),true,(100339/1000000)⟩, ⟨areaIndex (5,7,8),true,(104047/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(51899/62500)⟩, ⟨areaIndex (2,4,5),false,(294437/1000000)⟩, ⟨areaIndex (2,3,5),false,(648833/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[3, 469, 33, 483, 63, 66],⟨areaIndex (3,4,8),true,(20711/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[4, 470, 34, 484, 483, 31],⟨areaIndex (4,8,9),true,(19279/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[459, 0, 16, 485, 459],⟨areaIndex (2,8,9),false,(58287/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 469, 423, 36, 66, 2, 480],⟨areaIndex (3,4,7),true,(210129/1000000)⟩⟩,
   .support 57 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [15, 40] ⟨areaIndex (0,2,3),false,(374361/500000)⟩, .regular ⟨.polynomial 34,[25, 474],⟨areaIndex (1,3,4),true,(352937/500000)⟩⟩,
   .regular ⟨.polynomial 35,[26, 475],⟨areaIndex (2,3,4),true,(352937/500000)⟩⟩, .regular ⟨.polynomial 36,[12, 512, 500],⟨areaIndex (0,1,3),true,(208451/500000)⟩⟩,
   .regular ⟨.polynomial 58,[32, 31, 7],⟨areaIndex (0,3,4),true,(13019/25000)⟩⟩, .regular ⟨.polynomial 71,[502, 13, 56],⟨areaIndex (1,3,5),true,(421927/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 44, 479],⟨areaIndex (1,4,7),true,(174409/500000)⟩⟩, .regular ⟨.polynomial 72,[20, 36, 7],⟨areaIndex (2,4,7),false,(128319/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(128319/250000)⟩, ⟨areaIndex (1,4,7),true,(174409/500000)⟩, ⟨areaIndex (1,3,5),true,(421927/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(13019/25000)⟩, ⟨areaIndex (0,1,3),true,(208451/500000)⟩, ⟨areaIndex (2,3,4),true,(352937/500000)⟩,
   ⟨areaIndex (1,3,4),true,(352937/500000)⟩, ⟨areaIndex (0,2,3),false,(374361/500000)⟩, ⟨areaIndex (3,4,7),true,(210129/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(58287/100000)⟩, ⟨areaIndex (4,8,9),true,(19279/125000)⟩, ⟨areaIndex (3,4,8),true,(20711/125000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 0,[21, 495, 11],⟨areaIndex (2,3,8),false,(35731/62500)⟩⟩, .regular ⟨.polynomial 39,[12, 488, 483],⟨areaIndex (3,4,5),true,(43961/125000)⟩⟩,
   .regular ⟨.polynomial 84,[484, 12, 43],⟨areaIndex (4,5,9),true,(357041/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 59, 524, 9, 41],⟨areaIndex (0,1,4),true,(81511/500000)⟩⟩,
   .regular ⟨.polynomial 59,[65, 59, 28, 9, 27],⟨areaIndex (1,2,4),true,(31391/250000)⟩⟩, .regular ⟨.polynomial 59,[57, 28, 66, 60, 10],⟨areaIndex (1,2,5),false,(379333/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[1, 503, 514, 11, 475],⟨areaIndex (1,2,3),true,(93149/1000000)⟩⟩, .regular ⟨.polynomial 43,[481, 30, 38, 5, 12],⟨areaIndex (0,3,5),false,(567789/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[57, 16, 525, 6, 482],⟨areaIndex (3,5,7),true,(98413/1000000)⟩⟩, .regular ⟨.polynomial 69,[12, 493, 526, 498, 23],⟨areaIndex (0,3,9),true,(29301/200000)⟩⟩,
   .regular ⟨.polynomial 65,[8, 494, 499, 1, 24],⟨areaIndex (3,5,9),true,(107439/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 9, 526, 17, 485],⟨areaIndex (1,4,5),true,(144879/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(144879/1000000)⟩, ⟨areaIndex (3,5,9),true,(107439/1000000)⟩, ⟨areaIndex (0,3,9),true,(29301/200000)⟩,
   ⟨areaIndex (3,5,7),true,(98413/1000000)⟩, ⟨areaIndex (0,3,5),false,(567789/1000000)⟩, ⟨areaIndex (1,2,3),true,(93149/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(379333/1000000)⟩, ⟨areaIndex (1,2,4),true,(31391/250000)⟩, ⟨areaIndex (0,1,4),true,(81511/500000)⟩,
   ⟨areaIndex (4,5,9),true,(357041/1000000)⟩, ⟨areaIndex (3,4,5),true,(43961/125000)⟩, ⟨areaIndex (2,3,8),false,(35731/62500)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 7,[56, 10, 527, 17, 486],⟨areaIndex (2,4,5),true,(170903/1000000)⟩⟩, .regular ⟨.polynomial 7,[487, 35, 528, 18, 11],⟨areaIndex (0,2,4),false,(261999/500000)⟩⟩,
   .regular ⟨.polynomial 66,[9, 25, 20, 509, 35],⟨areaIndex (1,4,8),true,(104109/1000000)⟩⟩, .regular ⟨.polynomial 8,[20, 496, 510, 23, 15],⟨areaIndex (3,4,8),true,(165969/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[511, 58, 510, 497, 16],⟨areaIndex (4,8,9),true,(77183/500000)⟩⟩, .regular ⟨.polynomial 45,[535, 15, 532, 516, 39],⟨areaIndex (0,3,5),true,(60617/250000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 40, 533, 517, 16],⟨areaIndex (0,2,5),false,(182681/500000)⟩⟩, .regular ⟨.polynomial 85,[527, 16, 62, 513, 490],⟨areaIndex (2,5,9),true,(122791/500000)⟩⟩,
   .regular ⟨.polynomial 67,[21, 56, 501, 24, 5, 537, 494],⟨areaIndex (1,7,8),true,(77087/500000)⟩⟩, .regular ⟨.polynomial 68,[48, 57, 502, 52, 516, 538, 495],⟨areaIndex (2,7,8),true,(149819/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[53, 10, 27, 543, 25, 46, 60],⟨areaIndex (0,2,4),true,(228083/1000000)⟩⟩, .regular ⟨.polynomial 13,[504, 520, 501, 28, 6, 60, 22],⟨areaIndex (4,7,9),true,(158841/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(158841/1000000)⟩, ⟨areaIndex (0,2,4),true,(228083/1000000)⟩, ⟨areaIndex (2,7,8),true,(149819/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(77087/500000)⟩, ⟨areaIndex (2,5,9),true,(122791/500000)⟩, ⟨areaIndex (0,2,5),false,(182681/500000)⟩,
   ⟨areaIndex (0,3,5),true,(60617/250000)⟩, ⟨areaIndex (4,8,9),true,(77183/500000)⟩, ⟨areaIndex (3,4,8),true,(165969/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(104109/1000000)⟩, ⟨areaIndex (0,2,4),false,(261999/500000)⟩, ⟨areaIndex (2,4,5),true,(170903/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 74,[511, 518, 43, 11, 13, 519, 45],⟨areaIndex (5,8,9),true,(110409/1000000)⟩⟩, .regular ⟨.polynomial 48,[29, 52, 28, 534, 21, 62, 498],⟨areaIndex (0,2,7),true,(229263/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 535, 14, 63, 28, 53, 499],⟨areaIndex (2,5,7),true,(105693/500000)⟩⟩, .regular ⟨.polynomial 50,[498, 50, 22, 16, 535, 25, 521],⟨areaIndex (1,3,5),false,(153907/200000)⟩⟩,
   .regular ⟨.polynomial 19,[23, 512, 522, 533, 536, 36, 499],⟨areaIndex (2,3,7),true,(107079/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 516, 544, 57, 547, 13, 51],⟨areaIndex (0,3,8),true,(9537/40000)⟩⟩,
   .regular ⟨.polynomial 53,[61, 512, 12, 525, 548, 14, 53],⟨areaIndex (0,4,8),true,(7479/62500)⟩⟩, .regular ⟨.polynomial 20,[62, 513, 36, 49, 8, 518, 505],⟨areaIndex (2,5,8),true,(40849/250000)⟩⟩,
   .regular ⟨.polynomial 75,[9, 52, 547, 10, 550, 513, 54],⟨areaIndex (0,7,8),true,(31459/200000)⟩⟩, .regular ⟨.polynomial 21,[38, 511, 522, 11, 530, 514, 502],⟨areaIndex (3,7,8),true,(53143/500000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 551, 5],⟨areaIndex (0,2,3),true,(214671/500000)⟩⟩, .regular ⟨.polynomial 77,[540, 51, 26],⟨areaIndex (1,3,5),true,(422309/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(422309/1000000)⟩, ⟨areaIndex (0,2,3),true,(214671/500000)⟩, ⟨areaIndex (3,7,8),true,(53143/500000)⟩,
   ⟨areaIndex (0,7,8),true,(31459/200000)⟩, ⟨areaIndex (2,5,8),true,(40849/250000)⟩, ⟨areaIndex (0,4,8),true,(7479/62500)⟩,
   ⟨areaIndex (0,3,8),true,(9537/40000)⟩, ⟨areaIndex (2,3,7),true,(107079/1000000)⟩, ⟨areaIndex (1,3,5),false,(153907/200000)⟩,
   ⟨areaIndex (2,5,7),true,(105693/500000)⟩, ⟨areaIndex (0,2,7),true,(229263/1000000)⟩, ⟨areaIndex (5,8,9),true,(110409/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 63,[541, 15, 2],⟨areaIndex (1,3,8),true,(17673/50000)⟩⟩, .regular ⟨.polynomial 86,[8, 10, 28],⟨areaIndex (2,3,5),true,(208439/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 16, 4],⟨areaIndex (2,3,8),true,(22699/62500)⟩⟩, .regular ⟨.polynomial 29,[534, 17, 520],⟨areaIndex (2,4,7),true,(335819/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 472, 518],⟨areaIndex (2,8,9),true,(398317/1000000)⟩⟩, .regular ⟨.polynomial 31,[25, 528, 523],⟨areaIndex (3,4,5),true,(351969/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[35],⟨areaIndex (1,2,5),true,(93149/1000000)⟩⟩, .regular ⟨.polynomial 83,[37],⟨areaIndex (1,2,3),false,(379333/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,5),false,(648031/1000000)⟩⟩, .regular ⟨.polynomial 33,[50],⟨areaIndex (2,4,5),false,(147063/500000)⟩⟩,
   .regular ⟨.polynomial 33,[33],⟨areaIndex (2,3,4),false,(829097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[54, 18, 564, 21, 65, 15, 534],⟨areaIndex (5,7,8),true,(26053/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26053/250000)⟩, ⟨areaIndex (2,3,4),false,(829097/1000000)⟩, ⟨areaIndex (2,4,5),false,(147063/500000)⟩,
   ⟨areaIndex (2,3,5),false,(648031/1000000)⟩, ⟨areaIndex (1,2,3),false,(379333/1000000)⟩, ⟨areaIndex (1,2,5),true,(93149/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(351969/1000000)⟩, ⟨areaIndex (2,8,9),true,(398317/1000000)⟩, ⟨areaIndex (2,4,7),true,(335819/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(22699/62500)⟩, ⟨areaIndex (2,3,5),true,(208439/500000)⟩, ⟨areaIndex (1,3,8),true,(17673/50000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[60, 529, 15, 17, 38, 537, 532],⟨areaIndex (3,8,9),true,(25179/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[522, 33, 34, 12, 570, 31, 564],⟨areaIndex (0,5,8),true,(69/625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 58, 10, 21, 574, 54, 46],⟨areaIndex (0,1,7),true,(233237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 59, 11, 22, 8, 15, 39],⟨areaIndex (1,5,7),true,(233153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[5, 60, 12, 23, 5],⟨areaIndex (2,4,7),false,(511889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[6, 61, 13, 24, 6],⟨areaIndex (3,4,7),false,(386199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[7, 38, 549, 15, 49, 60],⟨areaIndex (1,4,8),true,(104313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[10, 46, 28, 26, 41, 529, 570],⟨areaIndex (0,4,7),false,(321941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[3, 537, 34, 551, 61, 64],⟨areaIndex (3,4,8),true,(166419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[4, 538, 35, 552, 551, 33],⟨areaIndex (4,8,9),true,(2421/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[527, 0, 17, 553, 527],⟨areaIndex (2,8,9),false,(291079/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 537, 491, 37, 64, 2, 548],⟨areaIndex (3,4,7),true,(210517/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(210517/1000000)⟩, ⟨areaIndex (2,8,9),false,(291079/500000)⟩, ⟨areaIndex (4,8,9),true,(2421/15625)⟩,
   ⟨areaIndex (3,4,8),true,(166419/1000000)⟩, ⟨areaIndex (0,4,7),false,(321941/500000)⟩, ⟨areaIndex (1,4,8),true,(104313/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(386199/1000000)⟩, ⟨areaIndex (2,4,7),false,(511889/1000000)⟩, ⟨areaIndex (1,5,7),true,(233153/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(233237/1000000)⟩, ⟨areaIndex (0,5,8),true,(69/625)⟩, ⟨areaIndex (3,8,9),true,(25179/250000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.support 57 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [15, 41] ⟨areaIndex (0,2,3),false,(746403/1000000)⟩, .regular ⟨.polynomial 34,[27, 542],⟨areaIndex (1,3,4),true,(88267/125000)⟩⟩,
   .regular ⟨.polynomial 35,[28, 543],⟨areaIndex (2,3,4),true,(88267/125000)⟩⟩, .regular ⟨.polynomial 36,[12, 580, 568],⟨areaIndex (0,1,3),true,(419237/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[34, 33, 7],⟨areaIndex (0,3,4),true,(131127/250000)⟩⟩, .regular ⟨.polynomial 70,[538, 570, 5],⟨areaIndex (1,4,7),false,(147697/250000)⟩⟩,
   .regular ⟨.polynomial 71,[571, 14, 57],⟨areaIndex (1,3,5),true,(212283/500000)⟩⟩, .regular ⟨.polynomial 38,[12, 46, 548],⟨areaIndex (1,4,7),true,(351487/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[21, 39, 8],⟨areaIndex (2,4,7),false,(511501/1000000)⟩⟩, .regular ⟨.polynomial 0,[22, 564, 12],⟨areaIndex (2,3,8),false,(284839/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 557, 552],⟨areaIndex (3,4,5),true,(352419/1000000)⟩⟩, .regular ⟨.polynomial 40,[553, 552, 23],⟨areaIndex (4,5,7),true,(72553/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(72553/250000)⟩, ⟨areaIndex (3,4,5),true,(352419/1000000)⟩, ⟨areaIndex (2,3,8),false,(284839/500000)⟩,
   ⟨areaIndex (2,4,7),false,(511501/1000000)⟩, ⟨areaIndex (1,4,7),true,(351487/1000000)⟩, ⟨areaIndex (1,3,5),true,(212283/500000)⟩,
   ⟨areaIndex (1,4,7),false,(147697/250000)⟩, ⟨areaIndex (0,3,4),true,(131127/250000)⟩, ⟨areaIndex (0,1,3),true,(419237/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(88267/125000)⟩, ⟨areaIndex (1,3,4),true,(88267/125000)⟩, ⟨areaIndex (0,2,3),false,(746403/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 84,[554, 14, 47],⟨areaIndex (4,5,9),true,(358353/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 61, 594, 11, 45],⟨areaIndex (0,1,4),true,(164267/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[67, 61, 31, 11, 29],⟨areaIndex (1,2,4),true,(63033/500000)⟩⟩, .regular ⟨.polynomial 80,[0, 572, 583, 12, 544],⟨areaIndex (1,2,3),true,(18647/200000)⟩⟩,
   .regular ⟨.polynomial 80,[32, 545, 1, 573, 13],⟨areaIndex (1,2,9),false,(107331/250000)⟩⟩, .regular ⟨.polynomial 64,[59, 17, 594, 6, 551],⟨areaIndex (3,5,7),true,(12343/125000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 562, 595, 567, 24],⟨areaIndex (0,3,9),true,(148701/1000000)⟩⟩, .regular ⟨.polynomial 65,[8, 563, 568, 1, 25],⟨areaIndex (3,5,9),true,(108643/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 9, 595, 18, 554],⟨areaIndex (1,4,5),true,(36391/250000)⟩⟩, .regular ⟨.polynomial 7,[58, 10, 596, 18, 555],⟨areaIndex (2,4,5),true,(172059/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[556, 36, 597, 19, 11],⟨areaIndex (0,2,4),false,(522093/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 26, 21, 578, 36],⟨areaIndex (1,4,8),true,(104511/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(104511/1000000)⟩, ⟨areaIndex (0,2,4),false,(522093/1000000)⟩, ⟨areaIndex (2,4,5),true,(172059/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(36391/250000)⟩, ⟨areaIndex (3,5,9),true,(108643/1000000)⟩, ⟨areaIndex (0,3,9),true,(148701/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(12343/125000)⟩, ⟨areaIndex (1,2,9),false,(107331/250000)⟩, ⟨areaIndex (1,2,3),true,(18647/200000)⟩,
   ⟨areaIndex (1,2,4),true,(63033/500000)⟩, ⟨areaIndex (0,1,4),true,(164267/1000000)⟩, ⟨areaIndex (4,5,9),true,(358353/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 73,[18, 38, 3, 44, 12],⟨areaIndex (1,2,4),false,(430317/1000000)⟩⟩, .regular ⟨.polynomial 8,[22, 566, 580, 25, 16],⟨areaIndex (3,4,8),true,(166663/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[581, 62, 580, 567, 17],⟨areaIndex (4,8,9),true,(155061/1000000)⟩⟩, .regular ⟨.polynomial 45,[605, 16, 602, 49, 41],⟨areaIndex (0,3,5),true,(60811/250000)⟩⟩,
   .regular ⟨.polynomial 61,[606, 16, 603, 61, 42],⟨areaIndex (0,5,7),true,(793/5000)⟩⟩, .regular ⟨.polynomial 87,[607, 16, 604, 69, 43],⟨areaIndex (0,5,9),true,(95479/500000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 60, 571, 26, 6, 607, 564],⟨areaIndex (1,7,8),true,(156109/1000000)⟩⟩, .regular ⟨.polynomial 68,[51, 61, 572, 56, 586, 608, 565],⟨areaIndex (2,7,8),true,(75777/500000)⟩⟩,
   .regular ⟨.polynomial 62,[57, 11, 29, 613, 27, 49, 64],⟨areaIndex (0,2,4),true,(230041/1000000)⟩⟩, .regular ⟨.polynomial 13,[574, 590, 571, 30, 6, 64, 23],⟨areaIndex (4,7,9),true,(39901/250000)⟩⟩,
   .regular ⟨.polynomial 15,[599, 588, 578, 19, 598, 54, 47],⟨areaIndex (1,7,9),true,(25931/200000)⟩⟩, .regular ⟨.polynomial 74,[582, 589, 46, 13, 15, 590, 48],⟨areaIndex (5,8,9),true,(110933/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(110933/1000000)⟩, ⟨areaIndex (1,7,9),true,(25931/200000)⟩, ⟨areaIndex (4,7,9),true,(39901/250000)⟩,
   ⟨areaIndex (0,2,4),true,(230041/1000000)⟩, ⟨areaIndex (2,7,8),true,(75777/500000)⟩, ⟨areaIndex (1,7,8),true,(156109/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(95479/500000)⟩, ⟨areaIndex (0,5,7),true,(793/5000)⟩, ⟨areaIndex (0,3,5),true,(60811/250000)⟩,
   ⟨areaIndex (4,8,9),true,(155061/1000000)⟩, ⟨areaIndex (3,4,8),true,(166663/1000000)⟩, ⟨areaIndex (1,2,4),false,(430317/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 48,[32, 56, 31, 605, 22, 67, 569],⟨areaIndex (0,2,7),true,(231639/1000000)⟩⟩, .regular ⟨.polynomial 49,[26, 606, 16, 68, 30, 57, 570],⟨areaIndex (2,5,7),true,(42701/200000)⟩⟩,
   .regular ⟨.polynomial 19,[23, 582, 592, 603, 606, 38, 569],⟨areaIndex (2,3,7),true,(107171/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 586, 614, 60, 617, 13, 53],⟨areaIndex (0,3,8),true,(240269/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[65, 582, 12, 595, 618, 14, 55],⟨areaIndex (0,4,8),true,(60221/500000)⟩⟩, .regular ⟨.polynomial 20,[66, 583, 38, 51, 8, 588, 575],⟨areaIndex (2,5,8),true,(82041/500000)⟩⟩,
   .regular ⟨.polynomial 75,[9, 54, 617, 10, 620, 583, 56],⟨areaIndex (0,7,8),true,(158831/1000000)⟩⟩, .regular ⟨.polynomial 21,[40, 581, 592, 11, 600, 584, 572],⟨areaIndex (3,7,8),true,(10651/100000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 621, 5],⟨areaIndex (0,2,3),true,(43181/100000)⟩⟩, .regular ⟨.polynomial 63,[610, 14, 1],⟨areaIndex (1,3,8),true,(355619/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 15, 587],⟨areaIndex (1,4,7),true,(17681/50000)⟩⟩, .regular ⟨.polynomial 86,[8, 9, 29],⟨areaIndex (2,3,5),true,(20971/50000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(20971/50000)⟩, ⟨areaIndex (1,4,7),true,(17681/50000)⟩, ⟨areaIndex (1,3,8),true,(355619/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(43181/100000)⟩, ⟨areaIndex (3,7,8),true,(10651/100000)⟩, ⟨areaIndex (0,7,8),true,(158831/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(82041/500000)⟩, ⟨areaIndex (0,4,8),true,(60221/500000)⟩, ⟨areaIndex (0,3,8),true,(240269/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(107171/1000000)⟩, ⟨areaIndex (2,5,7),true,(42701/200000)⟩, ⟨areaIndex (0,2,7),true,(231639/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 29,[603, 16, 589],⟨areaIndex (2,4,7),true,(168777/500000)⟩⟩, .regular ⟨.polynomial 30,[17, 541, 587],⟨areaIndex (2,8,9),true,(100013/250000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 597, 592],⟨areaIndex (3,4,5),true,(352663/1000000)⟩⟩, .regular ⟨.polynomial 88,[593, 24, 15],⟨areaIndex (4,5,9),true,(179497/500000)⟩⟩,
   .regular ⟨.polynomial 83,[36],⟨areaIndex (1,2,5),true,(18647/200000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,5),false,(647337/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (3,4,5),false,(29029/50000)⟩⟩, .regular ⟨.polynomial 33,[52],⟨areaIndex (2,4,5),false,(36733/125000)⟩⟩,
   .regular ⟨.polynomial 33,[34],⟨areaIndex (2,3,4),false,(827941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[56, 18, 634, 20, 67, 15, 604],⟨areaIndex (5,7,8),true,(52177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[62, 599, 15, 17, 39, 607, 602],⟨areaIndex (3,8,9),true,(20209/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,5, false⟩,[592, 59, 12, 624, 6, 5, 3],⟨areaIndex (2,5,7),false,(436251/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(436251/1000000)⟩, ⟨areaIndex (3,8,9),true,(20209/200000)⟩, ⟨areaIndex (5,7,8),true,(52177/500000)⟩,
   ⟨areaIndex (2,3,4),false,(827941/1000000)⟩, ⟨areaIndex (2,4,5),false,(36733/125000)⟩, ⟨areaIndex (3,4,5),false,(29029/50000)⟩,
   ⟨areaIndex (2,3,5),false,(647337/1000000)⟩, ⟨areaIndex (1,2,5),true,(18647/200000)⟩, ⟨areaIndex (4,5,9),true,(179497/500000)⟩,
   ⟨areaIndex (3,4,5),true,(352663/1000000)⟩, ⟨areaIndex (2,8,9),true,(100013/250000)⟩, ⟨areaIndex (2,4,7),true,(168777/500000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[593, 34, 36, 14, 641, 32, 635],⟨areaIndex (0,5,8),true,(110557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[4, 61, 12, 22, 4],⟨areaIndex (2,4,7),false,(510253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 62, 13, 23, 6, 7],⟨areaIndex (4,5,7),false,(432527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[1, 604, 31, 618, 60, 63],⟨areaIndex (3,4,8),true,(167071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[2, 605, 32, 619, 618, 30],⟨areaIndex (4,8,9),true,(7779/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[594, 0, 15, 620, 594],⟨areaIndex (2,8,9),false,(290761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 604, 558, 34, 63, 2, 615],⟨areaIndex (3,4,7),true,(105431/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 9, 608, 609, 46, 61],⟨areaIndex (1,4,8),false,(72481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[5, 10, 609, 610, 12, 8],⟨areaIndex (2,5,8),false,(154049/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(154049/500000)⟩, ⟨areaIndex (1,4,8),false,(72481/250000)⟩, ⟨areaIndex (3,4,7),true,(105431/500000)⟩,
   ⟨areaIndex (2,8,9),false,(290761/500000)⟩, ⟨areaIndex (4,8,9),true,(7779/50000)⟩, ⟨areaIndex (3,4,8),true,(167071/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(432527/1000000)⟩, ⟨areaIndex (2,4,7),false,(510253/1000000)⟩, ⟨areaIndex (0,5,8),true,(110557/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(419237/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(43181/100000)⟩, ⟨areaIndex (0,2,4),false,(522093/1000000)⟩, ⟨areaIndex (0,3,5),true,(60811/250000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(240269/1000000)⟩, ⟨areaIndex (0,3,9),true,(148701/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(793/5000)⟩, ⟨areaIndex (0,5,8),true,(110557/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(95479/500000)⟩, ⟨areaIndex (0,7,8),true,(158831/1000000)⟩, ⟨areaIndex (1,2,4),false,(430317/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(107331/250000)⟩, ⟨areaIndex (1,3,4),true,(88267/125000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(72481/250000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(25931/200000)⟩, ⟨areaIndex (2,3,4),true,(88267/125000)⟩, ⟨areaIndex (2,3,5),false,(647337/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(168777/500000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),false,(154049/500000)⟩, ⟨areaIndex (2,8,9),true,(100013/250000)⟩, ⟨areaIndex (3,4,5),true,(352663/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(105431/500000)⟩, ⟨areaIndex (3,4,8),true,(167071/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(108643/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(20209/200000)⟩, ⟨areaIndex (4,5,7),true,(72553/250000)⟩, ⟨areaIndex (4,5,9),true,(179497/500000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(7779/50000)⟩, ⟨areaIndex (5,7,8),true,(52177/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmmmStage0
