module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((32/125),(907/1000)), ((119863/1000000),(196203/250000)), ((21133/200000),(788577/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(5234489787859/6280000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (5234489787859/6280000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 4 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 0 3 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 3 5 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 1 2 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 1 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 8 0 1 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 8 0 1 3 4

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 1 3 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[(1,3,8),(0,1,3)]), ((-1023/1000),[(1,3,8)]), ((1023/1000),[(0,3,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[(0,1,3),(1,3,8)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,1,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,4,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,4,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,8,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (4,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 4 2 3 5 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 7 1 3 4 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 3 0 2 4 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 1 3 2 4 5 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 4 0 1 3 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 4 1 3 7 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 3 5 0 2 8 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 3 7 1 2 4 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 5 8 1 3 4 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 7 9 0 1 4 5

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,2,7,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (1,7,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (2,4,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,5,7,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (4,5,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def terms74 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms75 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation76 : Relation := .fan (0,2,3) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (1,3,8) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (2,3,4) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 0 2 1 3 4 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 0 3 1 4 7 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 2 4 0 3 5 8

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 2 7 0 3 5 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 3 7 0 1 4 5

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 3 8 0 1 4 5

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 5 8 0 2 3 4

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (0,1,7,9)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (1,4,7,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (2,3,5,7)

def clause91 : Clause := [(relation91.index facts true).getD []]

def terms92 : SignedPoly := [((-1),[(0,4,7),(0,3,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(0,3,7)])]

def clause92 : Clause := [(terms92.index facts).getD []]

theorem clause92_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause92).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms92 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms92,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation93 : Relation := .fan (1,2,4) 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨4,0,1,7,8⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 0 3 1 2 4 8

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 0 7 3 4 5 8

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 0 9 2 3 4 5

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 0 9 2 3 5 8

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 1 3 0 4 7 8

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 1 3 0 7 8 9

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .six 2 8 0 1 3 7

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 2 8 1 3 7 9

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .six 3 4 1 7 8 9

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .six 4 7 0 3 5 8

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .six 4 8 0 1 5 7

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .six 7 9 2 3 4 5

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .affine (0,1,4,5)

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .affine (1,4,5,7)

def clause119 : Clause := [(relation119.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   clause74_holds S hbox hs,
   clause75_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   clause92_holds S hs,
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 17, 13],⟨areaIndex (3,4,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 1,[40, 34, 38, 37, 2],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 32, 35, 34, 5],⟨areaIndex (1,7,9),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 22, 51, 39, 9],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 27, 35, 33, 8],⟨areaIndex (3,4,8),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 27, 35, 28, 9],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 19, 31, 23, 6],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 7,[54, 40, 48, 43, 52, 41, 16],⟨areaIndex (4,7,9),true,(132241/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 65, 49, 44, 57, 40, 9],⟨areaIndex (0,3,7),true,(56087/500000)⟩⟩, .regular ⟨.polynomial 9,[20, 45, 24, 5, 25, 41, 10],⟨areaIndex (3,5,7),true,(112703/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 27, 33, 61, 56, 38, 10],⟨areaIndex (0,2,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 11,[50, 28, 34, 46, 42, 39, 11],⟨areaIndex (1,2,8),true,(176901/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(176901/1000000)⟩, ⟨areaIndex (0,2,8),true,(125473/1000000)⟩, ⟨areaIndex (3,5,7),true,(112703/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(56087/500000)⟩, ⟨areaIndex (4,7,9),true,(132241/1000000)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩,
   ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (3,4,8),true,(116627/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩,
   ⟨areaIndex (1,7,9),true,(101183/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (3,4,8),false,(79607/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 29, 24, 47, 43, 2, 12],⟨areaIndex (1,7,8),true,(12861/100000)⟩⟩, .regular ⟨.polynomial 13,[71, 25, 47, 59, 4, 44, 12],⟨areaIndex (0,1,7),true,(56563/500000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 27, 50, 57, 71, 31, 20],⟨areaIndex (1,5,8),true,(118183/1000000)⟩⟩, .regular ⟨.polynomial 15,[51, 25, 33, 2, 48, 27, 16],⟨areaIndex (3,7,8),true,(19043/200000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 7, 50],⟨areaIndex (0,1,3),true,(3183/10000)⟩⟩, .regular ⟨.polynomial 17,[70, 8, 44],⟨areaIndex (0,2,3),true,(149087/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 64, 41],⟨areaIndex (0,2,4),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 19,[69, 65, 14],⟨areaIndex (0,3,4),true,(302627/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[66, 60, 14],⟨areaIndex (0,4,9),true,(302627/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 52, 44],⟨areaIndex (1,2,4),true,(362901/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 53, 17],⟨areaIndex (1,3,8),false,(342339/500000)⟩⟩, .regular ⟨.polynomial 23,[57, 10, 7],⟨areaIndex (1,3,8),true,(12673/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(12673/40000)⟩, ⟨areaIndex (1,3,8),false,(342339/500000)⟩, ⟨areaIndex (1,2,4),true,(362901/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(302627/1000000)⟩, ⟨areaIndex (0,3,4),true,(302627/1000000)⟩, ⟨areaIndex (0,2,4),true,(311473/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(149087/500000)⟩, ⟨areaIndex (0,1,3),true,(3183/10000)⟩, ⟨areaIndex (3,7,8),true,(19043/200000)⟩,
   ⟨areaIndex (1,5,8),true,(118183/1000000)⟩, ⟨areaIndex (0,1,7),true,(56563/500000)⟩, ⟨areaIndex (1,7,8),true,(12861/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[55, 11, 36],⟨areaIndex (1,4,7),true,(31461/100000)⟩⟩, .regular ⟨.polynomial 25,[52, 46, 9],⟨areaIndex (2,3,8),true,(56243/200000)⟩⟩,
   .regular ⟨.polynomial 26,[49, 19, 39],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 27,[22, 44, 40],⟨areaIndex (3,4,5),true,(302627/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (0,1,3),false,(697373/1000000)⟩⟩, .regular ⟨.polynomial 28,[12],⟨areaIndex (0,3,4),false,(6817/10000)⟩⟩,
   .regular ⟨.polynomial 29,[66],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .support 30 ⟨areaIndex (1,3,8), areaIndex (0,1,3), areaIndex (0,3,8), (1023/1000)⟩ [7, 2] ⟨areaIndex (0,3,8),true,(100847/1000000)⟩,
   .support 31 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [15, 9] ⟨areaIndex (0,1,8),true,(52633/500000)⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,5),false,(697373/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 69, 26, 21, 87, 72, 61],⟨areaIndex (2,7,9),true,(29451/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(29451/250000)⟩, ⟨areaIndex (2,3,4),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(697373/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(52633/500000)⟩, ⟨areaIndex (0,3,8),true,(100847/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,3,4),false,(6817/10000)⟩, ⟨areaIndex (0,1,3),false,(697373/1000000)⟩, ⟨areaIndex (3,4,5),true,(302627/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(37083/125000)⟩, ⟨areaIndex (2,3,8),true,(56243/200000)⟩, ⟨areaIndex (1,4,7),true,(31461/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[7, 70, 27, 22, 79, 21, 53],⟨areaIndex (5,7,8),true,(1941/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[45, 34, 78, 23, 17, 73, 55],⟨areaIndex (3,4,7),true,(185503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[45, 2, 79, 91, 89, 66, 54],⟨areaIndex (3,5,7),true,(136279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[46, 3, 80, 92, 7, 13, 53],⟨areaIndex (3,7,8),true,(119553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 35, 86, 8, 81, 55, 32],⟨areaIndex (7,8,9),true,(19761/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[45, 64, 72, 29, 39, 44],⟨areaIndex (1,3,8),false,(166947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[46, 65, 73, 30, 79, 43],⟨areaIndex (1,8,9),false,(668769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[47, 66, 74, 31, 48, 8],⟨areaIndex (2,3,8),false,(617913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[47, 6, 19, 78, 47],⟨areaIndex (1,4,7),false,(307901/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[48, 7, 20, 79, 78, 75],⟨areaIndex (1,7,9),true,(52443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[49, 8, 21, 80, 47, 64],⟨areaIndex (4,7,9),false,(453979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 7, 34, 81, 84, 73, 67],⟨areaIndex (2,7,9),true,(118903/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(118903/1000000)⟩, ⟨areaIndex (4,7,9),false,(453979/1000000)⟩, ⟨areaIndex (1,7,9),true,(52443/500000)⟩,
   ⟨areaIndex (1,4,7),false,(307901/500000)⟩, ⟨areaIndex (2,3,8),false,(617913/1000000)⟩, ⟨areaIndex (1,8,9),false,(668769/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(166947/250000)⟩, ⟨areaIndex (7,8,9),true,(19761/200000)⟩, ⟨areaIndex (3,7,8),true,(119553/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(136279/1000000)⟩, ⟨areaIndex (3,4,7),true,(185503/1000000)⟩, ⟨areaIndex (5,7,8),true,(1941/20000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 60, 35, 79, 84, 10],⟨areaIndex (3,4,8),true,(16603/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[4, 61, 36, 80, 79, 41],⟨areaIndex (4,8,9),true,(124781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[7, 9, 4, 37, 86, 1, 68],⟨areaIndex (3,4,7),true,(94019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 11, 72, 78, 110, 34, 18],⟨areaIndex (0,1,7),true,(25751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[52, 65, 69, 3, 34, 33, 106],⟨areaIndex (0,2,8),true,(8023/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[53, 66, 70, 4, 44, 100, 97],⟨areaIndex (0,7,8),true,(125671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[54, 67, 71, 5, 103, 33, 96],⟨areaIndex (0,8,9),true,(6319/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[55, 68, 72, 6, 83, 28],⟨areaIndex (2,5,8),true,(28369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[56, 69, 73, 7, 71, 48, 67],⟨areaIndex (7,8,9),true,(6203/62500)⟩⟩, .regular ⟨.polynomial 34,[17, 69],⟨areaIndex (1,3,4),true,(719403/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[70, 1],⟨areaIndex (1,4,9),true,(349549/500000)⟩⟩, .regular ⟨.polynomial 36,[7, 50, 93],⟨areaIndex (0,1,3),true,(333929/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(333929/1000000)⟩, ⟨areaIndex (1,4,9),true,(349549/500000)⟩, ⟨areaIndex (1,3,4),true,(719403/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(6203/62500)⟩, ⟨areaIndex (2,5,8),true,(28369/250000)⟩, ⟨areaIndex (0,8,9),true,(6319/50000)⟩,
   ⟨areaIndex (0,7,8),true,(125671/1000000)⟩, ⟨areaIndex (0,2,8),true,(8023/50000)⟩, ⟨areaIndex (0,1,7),true,(25751/200000)⟩,
   ⟨areaIndex (3,4,7),true,(94019/500000)⟩, ⟨areaIndex (4,8,9),true,(124781/1000000)⟩, ⟨areaIndex (3,4,8),true,(16603/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[8, 101, 14],⟨areaIndex (0,1,9),true,(326641/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 107, 84],⟨areaIndex (0,2,4),true,(17323/50000)⟩⟩,
   .regular ⟨.polynomial 39,[115, 103, 14],⟨areaIndex (0,2,9),true,(304903/1000000)⟩⟩, .regular ⟨.polynomial 40,[31, 109, 14],⟨areaIndex (0,3,4),true,(326671/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[110, 10, 76],⟨areaIndex (0,4,7),true,(311671/1000000)⟩⟩, .regular ⟨.polynomial 42,[111, 10, 15],⟨areaIndex (0,4,9),true,(344161/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[69, 100, 15],⟨areaIndex (1,4,7),false,(613267/1000000)⟩⟩, .regular ⟨.polynomial 44,[94, 88, 27],⟨areaIndex (2,3,8),true,(305553/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[91, 12, 81],⟨areaIndex (2,4,5),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 46,[93, 21, 61],⟨areaIndex (2,4,9),true,(21509/62500)⟩⟩,
   .regular ⟨.polynomial 47,[91, 22, 13],⟨areaIndex (2,8,9),true,(311151/1000000)⟩⟩, .regular ⟨.polynomial 0,[22, 88, 84],⟨areaIndex (3,4,5),true,(39853/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(39853/125000)⟩, ⟨areaIndex (2,8,9),true,(311151/1000000)⟩, ⟨areaIndex (2,4,9),true,(21509/62500)⟩,
   ⟨areaIndex (2,4,5),true,(74869/250000)⟩, ⟨areaIndex (2,3,8),true,(305553/1000000)⟩, ⟨areaIndex (1,4,7),false,(613267/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(344161/1000000)⟩, ⟨areaIndex (0,4,7),true,(311671/1000000)⟩, ⟨areaIndex (0,3,4),true,(326671/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(304903/1000000)⟩, ⟨areaIndex (0,2,4),true,(17323/50000)⟩, ⟨areaIndex (0,1,9),true,(326641/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[85, 84, 35],⟨areaIndex (4,5,7),true,(5661/20000)⟩⟩, .regular ⟨.polynomial 49,[132, 121, 129, 11, 42],⟨areaIndex (0,2,5),true,(133561/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 122, 130, 10, 43],⟨areaIndex (0,3,5),true,(20077/100000)⟩⟩, .regular ⟨.polynomial 51,[131, 10, 23, 123, 44],⟨areaIndex (0,5,7),true,(66927/500000)⟩⟩,
   .regular ⟨.polynomial 52,[132, 10, 15, 124, 45],⟨areaIndex (0,5,9),true,(203871/1000000)⟩⟩, .regular ⟨.polynomial 1,[55, 110, 114, 19, 78],⟨areaIndex (1,2,3),true,(2251/20000)⟩⟩,
   .regular ⟨.polynomial 2,[112, 19, 111, 53, 81],⟨areaIndex (1,7,9),true,(13177/125000)⟩⟩, .regular ⟨.polynomial 53,[61, 96, 4, 11, 45],⟨areaIndex (0,3,8),true,(12773/100000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 98, 22, 106, 45],⟨areaIndex (1,3,9),true,(55003/500000)⟩⟩, .regular ⟨.polynomial 55,[109, 99, 107, 9, 46],⟨areaIndex (3,5,9),true,(48579/500000)⟩⟩,
   .regular ⟨.polynomial 3,[139, 10, 130, 24, 52],⟨areaIndex (1,4,5),true,(18447/125000)⟩⟩, .regular ⟨.polynomial 56,[25, 95, 114, 32, 16],⟨areaIndex (3,4,8),true,(13761/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(13761/100000)⟩, ⟨areaIndex (1,4,5),true,(18447/125000)⟩, ⟨areaIndex (3,5,9),true,(48579/500000)⟩,
   ⟨areaIndex (1,3,9),true,(55003/500000)⟩, ⟨areaIndex (0,3,8),true,(12773/100000)⟩, ⟨areaIndex (1,7,9),true,(13177/125000)⟩,
   ⟨areaIndex (1,2,3),true,(2251/20000)⟩, ⟨areaIndex (0,5,9),true,(203871/1000000)⟩, ⟨areaIndex (0,5,7),true,(66927/500000)⟩,
   ⟨areaIndex (0,3,5),true,(20077/100000)⟩, ⟨areaIndex (0,2,5),true,(133561/1000000)⟩, ⟨areaIndex (4,5,7),true,(5661/20000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[115, 76, 25, 96, 17],⟨areaIndex (4,8,9),true,(126069/1000000)⟩⟩, .regular ⟨.polynomial 58,[20, 6, 126, 60, 38],⟨areaIndex (0,1,7),true,(6841/50000)⟩⟩,
   .regular ⟨.polynomial 59,[114, 132, 103, 24, 18, 134, 56],⟨areaIndex (2,5,8),true,(145697/1000000)⟩⟩, .regular ⟨.polynomial 60,[29, 128, 105, 1, 6, 22, 88],⟨areaIndex (0,3,7),true,(127377/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[26, 122, 112, 28, 23, 10, 91],⟨areaIndex (0,2,7),true,(54989/500000)⟩⟩, .regular ⟨.polynomial 7,[24, 8, 130, 31, 23, 123, 60],⟨areaIndex (4,7,9),true,(95499/500000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 124, 17, 12, 114, 125, 93],⟨areaIndex (2,5,7),true,(55011/500000)⟩⟩, .regular ⟨.polynomial 63,[31, 115, 125, 29, 3, 69, 56],⟨areaIndex (0,1,7),true,(19461/125000)⟩⟩,
   .regular ⟨.polynomial 64,[126, 22, 107, 70, 11, 116, 57],⟨areaIndex (1,7,9),true,(27009/250000)⟩⟩, .regular ⟨.polynomial 65,[40, 11, 22, 18, 30, 110, 59],⟨areaIndex (0,8,9),true,(30519/200000)⟩⟩,
   .regular ⟨.polynomial 11,[72, 111, 117, 129, 125, 122, 94],⟨areaIndex (1,2,8),true,(190261/1000000)⟩⟩, .regular ⟨.polynomial 12,[70, 112, 107, 130, 126, 56, 95],⟨areaIndex (1,7,8),true,(27607/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(27607/200000)⟩, ⟨areaIndex (1,2,8),true,(190261/1000000)⟩, ⟨areaIndex (0,8,9),true,(30519/200000)⟩,
   ⟨areaIndex (1,7,9),true,(27009/250000)⟩, ⟨areaIndex (0,1,7),true,(19461/125000)⟩, ⟨areaIndex (2,5,7),true,(55011/500000)⟩,
   ⟨areaIndex (4,7,9),true,(95499/500000)⟩, ⟨areaIndex (0,2,7),true,(54989/500000)⟩, ⟨areaIndex (0,3,7),true,(127377/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(145697/1000000)⟩, ⟨areaIndex (0,1,7),true,(6841/50000)⟩, ⟨areaIndex (4,8,9),true,(126069/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 66,[74, 111, 26, 130, 133, 45, 97],⟨areaIndex (2,3,7),true,(2327/25000)⟩⟩, .regular ⟨.polynomial 14,[37, 110, 39, 140, 154, 114, 67],⟨areaIndex (1,5,8),true,(79059/500000)⟩⟩,
   .regular ⟨.polynomial 67,[116, 0, 39, 115, 17, 111, 101],⟨areaIndex (5,8,9),true,(50291/500000)⟩⟩, .regular ⟨.polynomial 68,[16, 140, 147, 6, 155, 9, 68],⟨areaIndex (5,7,9),true,(67867/500000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 12, 134],⟨areaIndex (0,1,3),true,(75213/200000)⟩⟩, .regular ⟨.polynomial 17,[12, 13, 4],⟨areaIndex (0,2,3),true,(66087/200000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 143, 54],⟨areaIndex (0,2,9),true,(321881/1000000)⟩⟩, .regular ⟨.polynomial 19,[23, 149, 19],⟨areaIndex (0,3,4),true,(17917/50000)⟩⟩,
   .regular ⟨.polynomial 20,[150, 10, 19],⟨areaIndex (0,4,9),true,(23229/62500)⟩⟩, .regular ⟨.polynomial 21,[10, 136, 128],⟨areaIndex (1,2,4),true,(376261/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[140, 10, 66],⟨areaIndex (1,3,8),true,(87647/250000)⟩⟩, .regular ⟨.polynomial 24,[138, 11, 119],⟨areaIndex (1,4,7),true,(64807/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(64807/200000)⟩, ⟨areaIndex (1,3,8),true,(87647/250000)⟩, ⟨areaIndex (1,2,4),true,(376261/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(23229/62500)⟩, ⟨areaIndex (0,3,4),true,(17917/50000)⟩, ⟨areaIndex (0,2,9),true,(321881/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(66087/200000)⟩, ⟨areaIndex (0,1,3),true,(75213/200000)⟩, ⟨areaIndex (5,7,9),true,(67867/500000)⟩,
   ⟨areaIndex (5,8,9),true,(50291/500000)⟩, ⟨areaIndex (1,5,8),true,(79059/500000)⟩, ⟨areaIndex (2,3,7),true,(2327/25000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[12, 15, 51],⟨areaIndex (1,8,9),true,(345319/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 130, 69],⟨areaIndex (2,3,8),true,(305633/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[133, 23, 123],⟨areaIndex (2,4,5),true,(331697/1000000)⟩⟩, .regular ⟨.polynomial 71,[135, 63, 21],⟨areaIndex (2,4,9),true,(402901/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[21, 64, 12],⟨areaIndex (2,5,9),true,(364659/1000000)⟩⟩, .regular ⟨.polynomial 27,[29, 130, 126],⟨areaIndex (3,4,5),true,(32361/100000)⟩⟩,
   .regular ⟨.polynomial 73,[127, 29, 15],⟨areaIndex (4,5,9),true,(319651/1000000)⟩⟩, .regular ⟨.polynomial 28,[11],⟨areaIndex (0,1,3),false,(32083/50000)⟩⟩,
   .regular ⟨.polynomial 28,[15],⟨areaIndex (0,3,4),false,(124787/200000)⟩⟩, .regular ⟨.polynomial 29,[59],⟨areaIndex (0,1,4),false,(280597/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[7],⟨areaIndex (2,4,9),false,(668303/1000000)⟩⟩, .regular ⟨.polynomial 74,[7],⟨areaIndex (2,4,5),false,(597099/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(597099/1000000)⟩, ⟨areaIndex (2,4,9),false,(668303/1000000)⟩, ⟨areaIndex (0,1,4),false,(280597/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(124787/200000)⟩, ⟨areaIndex (0,1,3),false,(32083/50000)⟩, ⟨areaIndex (4,5,9),true,(319651/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(32361/100000)⟩, ⟨areaIndex (2,5,9),true,(364659/1000000)⟩, ⟨areaIndex (2,4,9),true,(402901/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(331697/1000000)⟩, ⟨areaIndex (2,3,8),true,(305633/1000000)⟩, ⟨areaIndex (1,8,9),true,(345319/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 75,[5],⟨areaIndex (2,5,9),false,(680349/1000000)⟩⟩, .support 30 ⟨areaIndex (1,3,8), areaIndex (0,1,3), areaIndex (0,3,8), (1023/1000)⟩ [14, 5] ⟨areaIndex (0,3,8),true,(130687/1000000)⟩,
   .regular ⟨.polynomial 32,[8],⟨areaIndex (2,3,5),false,(67639/100000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (2,3,4),false,(668303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 158, 36, 32, 181, 127],⟨areaIndex (1,4,7),false,(571839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 159, 37, 33, 22, 162, 151],⟨areaIndex (2,7,9),true,(126173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[134, 33, 167, 34, 22, 68, 144],⟨areaIndex (3,4,7),true,(197283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 43, 173, 5, 168, 142, 37],⟨areaIndex (7,8,9),true,(56763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[131, 1, 20, 162, 47, 69],⟨areaIndex (1,7,9),true,(56279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[132, 2, 21, 163, 130, 147],⟨areaIndex (4,7,9),false,(221787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[5, 142, 34, 161, 29, 13, 42],⟨areaIndex (0,3,8),false,(169557/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[6, 143, 35, 162, 73, 4],⟨areaIndex (3,4,8),true,(149083/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(149083/1000000)⟩, ⟨areaIndex (0,3,8),false,(169557/500000)⟩, ⟨areaIndex (4,7,9),false,(221787/500000)⟩,
   ⟨areaIndex (1,7,9),true,(56279/500000)⟩, ⟨areaIndex (7,8,9),true,(56763/500000)⟩, ⟨areaIndex (3,4,7),true,(197283/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(126173/1000000)⟩, ⟨areaIndex (1,4,7),false,(571839/1000000)⟩, ⟨areaIndex (2,3,4),false,(668303/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(67639/100000)⟩, ⟨areaIndex (0,3,8),true,(130687/1000000)⟩, ⟨areaIndex (2,5,9),false,(680349/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[7, 144, 36, 163, 51, 150, 147],⟨areaIndex (3,8,9),true,(19153/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[8, 145, 37, 164, 74, 43],⟨areaIndex (4,8,9),true,(144759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[135, 0, 25, 165, 190, 182, 57],⟨areaIndex (0,5,8),true,(104529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[136, 1, 26, 166, 138, 54],⟨areaIndex (1,3,8),false,(645107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[137, 2, 27, 167, 137],⟨areaIndex (1,8,9),false,(328273/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 9, 8, 41, 79, 5, 155],⟨areaIndex (3,4,7),true,(13183/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[19, 48, 12, 162, 76, 35],⟨areaIndex (0,2,7),true,(55101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[20, 49, 13, 163, 28, 26],⟨areaIndex (2,5,7),true,(14171/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[19, 40, 14, 0, 30, 157, 7],⟨areaIndex (3,7,8),true,(67941/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[141, 154, 158, 9, 39, 79, 67],⟨areaIndex (0,2,8),true,(49703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[142, 155, 159, 10, 54, 77, 66],⟨areaIndex (0,7,8),true,(19797/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[143, 156, 160, 11, 192, 38, 66],⟨areaIndex (0,8,9),true,(82837/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(82837/500000)⟩, ⟨areaIndex (0,7,8),true,(19797/125000)⟩, ⟨areaIndex (0,2,8),true,(49703/250000)⟩,
   ⟨areaIndex (3,7,8),true,(67941/500000)⟩, ⟨areaIndex (2,5,7),true,(14171/125000)⟩, ⟨areaIndex (0,2,7),true,(55101/500000)⟩,
   ⟨areaIndex (3,4,7),true,(13183/62500)⟩, ⟨areaIndex (1,8,9),false,(328273/500000)⟩, ⟨areaIndex (1,3,8),false,(645107/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(104529/1000000)⟩, ⟨areaIndex (4,8,9),true,(144759/1000000)⟩, ⟨areaIndex (3,8,9),true,(19153/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[144, 157, 161, 12, 159, 54, 44],⟨areaIndex (7,8,9),true,(119513/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 157],⟨areaIndex (1,3,4),true,(183933/250000)⟩⟩,
   .regular ⟨.polynomial 35,[158, 1],⟨areaIndex (1,4,9),true,(719363/1000000)⟩⟩, .regular ⟨.polynomial 37,[55, 188, 18],⟨areaIndex (0,1,9),true,(180623/500000)⟩⟩,
   .regular ⟨.polynomial 76,[9, 60, 51],⟨areaIndex (0,2,3),true,(330659/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 195, 172],⟨areaIndex (0,2,4),true,(96203/250000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 191, 24],⟨areaIndex (0,2,9),true,(527/1600)⟩⟩, .regular ⟨.polynomial 40,[29, 197, 19],⟨areaIndex (0,3,4),true,(37277/100000)⟩⟩,
   .regular ⟨.polynomial 41,[198, 9, 164],⟨areaIndex (0,4,7),true,(43047/125000)⟩⟩, .regular ⟨.polynomial 42,[199, 9, 19],⟨areaIndex (0,4,9),true,(403433/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[188, 58, 13],⟨areaIndex (1,3,8),true,(366917/1000000)⟩⟩, .regular ⟨.polynomial 78,[58, 179, 17],⟨areaIndex (2,3,4),true,(24813/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(24813/62500)⟩, ⟨areaIndex (1,3,8),true,(366917/1000000)⟩, ⟨areaIndex (0,4,9),true,(403433/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(43047/125000)⟩, ⟨areaIndex (0,3,4),true,(37277/100000)⟩, ⟨areaIndex (0,2,9),true,(527/1600)⟩,
   ⟨areaIndex (0,2,4),true,(96203/250000)⟩, ⟨areaIndex (0,2,3),true,(330659/1000000)⟩, ⟨areaIndex (0,1,9),true,(180623/500000)⟩,
   ⟨areaIndex (1,4,9),true,(719363/1000000)⟩, ⟨areaIndex (1,3,4),true,(183933/250000)⟩, ⟨areaIndex (7,8,9),true,(119513/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 44,[59, 177, 15],⟨areaIndex (2,3,8),true,(160981/500000)⟩⟩, .regular ⟨.polynomial 46,[181, 31, 67],⟨areaIndex (2,4,9),true,(410171/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[179, 32, 13],⟨areaIndex (2,8,9),true,(169343/500000)⟩⟩, .regular ⟨.polynomial 0,[27, 176, 172],⟨areaIndex (3,4,5),true,(335083/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[219, 208, 216, 10, 42],⟨areaIndex (0,2,5),true,(39591/250000)⟩⟩, .regular ⟨.polynomial 50,[60, 209, 217, 9, 43],⟨areaIndex (0,3,5),true,(248191/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[218, 9, 70, 210, 44],⟨areaIndex (0,5,7),true,(165739/1000000)⟩⟩, .regular ⟨.polynomial 52,[219, 9, 15, 211, 45],⟨areaIndex (0,5,9),true,(126721/500000)⟩⟩,
   .regular ⟨.polynomial 79,[63, 81, 220, 18, 166],⟨areaIndex (0,1,4),true,(125151/1000000)⟩⟩, .regular ⟨.polynomial 1,[59, 84, 202, 19, 166],⟨areaIndex (1,2,3),true,(15349/125000)⟩⟩,
   .regular ⟨.polynomial 2,[200, 19, 85, 58, 169],⟨areaIndex (1,7,9),true,(57333/500000)⟩⟩, .regular ⟨.polynomial 80,[66, 7, 5, 21, 50],⟨areaIndex (1,3,5),true,(247313/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(247313/500000)⟩, ⟨areaIndex (1,7,9),true,(57333/500000)⟩, ⟨areaIndex (1,2,3),true,(15349/125000)⟩,
   ⟨areaIndex (0,1,4),true,(125151/1000000)⟩, ⟨areaIndex (0,5,9),true,(126721/500000)⟩, ⟨areaIndex (0,5,7),true,(165739/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(248191/1000000)⟩, ⟨areaIndex (0,2,5),true,(39591/250000)⟩, ⟨areaIndex (3,4,5),true,(335083/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(169343/500000)⟩, ⟨areaIndex (2,4,9),true,(410171/1000000)⟩, ⟨areaIndex (2,3,8),true,(160981/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 53,[19, 185, 6, 11, 45],⟨areaIndex (0,3,8),true,(81801/500000)⟩⟩, .regular ⟨.polynomial 54,[3, 187, 23, 195, 45],⟨areaIndex (1,3,9),true,(11947/100000)⟩⟩,
   .regular ⟨.polynomial 55,[198, 188, 196, 10, 46],⟨areaIndex (3,5,9),true,(52257/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 11, 219, 25, 54],⟨areaIndex (1,4,5),true,(283/1600)⟩⟩,
   .regular ⟨.polynomial 56,[26, 184, 203, 34, 47],⟨areaIndex (3,4,8),true,(76979/500000)⟩⟩, .regular ⟨.polynomial 57,[204, 83, 26, 185, 48],⟨areaIndex (4,8,9),true,(74027/500000)⟩⟩,
   .regular ⟨.polynomial 58,[21, 7, 215, 66, 44],⟨areaIndex (0,1,7),true,(981/6250)⟩⟩, .regular ⟨.polynomial 81,[21, 190, 216, 193, 45],⟨areaIndex (0,3,9),true,(52041/500000)⟩⟩,
   .regular ⟨.polynomial 82,[30, 25, 194, 235, 6, 26, 177],⟨areaIndex (0,2,3),true,(6641/20000)⟩⟩, .regular ⟨.polynomial 83,[69, 8, 189, 76, 208, 89, 60],⟨areaIndex (1,7,8),true,(32001/200000)⟩⟩,
   .regular ⟨.polynomial 60,[32, 219, 196, 3, 8, 25, 179],⟨areaIndex (0,3,7),true,(138837/1000000)⟩⟩, .regular ⟨.polynomial 61,[29, 213, 203, 78, 26, 13, 182],⟨areaIndex (0,2,7),true,(15801/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(15801/125000)⟩, ⟨areaIndex (0,3,7),true,(138837/1000000)⟩, ⟨areaIndex (1,7,8),true,(32001/200000)⟩,
   ⟨areaIndex (0,2,3),true,(6641/20000)⟩, ⟨areaIndex (0,3,9),true,(52041/500000)⟩, ⟨areaIndex (0,1,7),true,(981/6250)⟩,
   ⟨areaIndex (4,8,9),true,(74027/500000)⟩, ⟨areaIndex (3,4,8),true,(76979/500000)⟩, ⟨areaIndex (1,4,5),true,(283/1600)⟩,
   ⟨areaIndex (3,5,9),true,(52257/500000)⟩, ⟨areaIndex (1,3,9),true,(11947/100000)⟩, ⟨areaIndex (0,3,8),true,(81801/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 7,[27, 10, 221, 34, 26, 214, 64],⟨areaIndex (4,7,9),true,(9169/40000)⟩⟩, .regular ⟨.polynomial 63,[80, 205, 215, 31, 2, 75, 57],⟨areaIndex (0,1,7),true,(184049/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[20, 205, 199, 32, 47, 26, 62],⟨areaIndex (0,3,8),true,(42023/250000)⟩⟩, .regular ⟨.polynomial 64,[217, 25, 198, 77, 13, 207, 59],⟨areaIndex (1,7,9),true,(126063/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[22, 205, 201, 4, 49, 87, 53],⟨areaIndex (2,5,7),true,(65711/500000)⟩⟩, .regular ⟨.polynomial 65,[43, 14, 26, 23, 34, 202, 62],⟨areaIndex (0,8,9),true,(100141/500000)⟩⟩,
   .regular ⟨.polynomial 11,[80, 203, 209, 18, 217, 214, 186],⟨areaIndex (1,2,8),true,(102457/500000)⟩⟩, .regular ⟨.polynomial 86,[15, 8, 235, 221, 243, 49, 69],⟨areaIndex (3,5,7),true,(23531/125000)⟩⟩,
   .regular ⟨.polynomial 66,[82, 203, 30, 222, 225, 50, 189],⟨areaIndex (2,3,7),true,(25929/250000)⟩⟩, .regular ⟨.polynomial 87,[24, 206, 237, 34, 245, 16, 58],⟨areaIndex (1,4,5),true,(11073/62500)⟩⟩,
   .regular ⟨.polynomial 14,[89, 203, 44, 55, 25, 207, 73],⟨areaIndex (1,5,8),true,(98983/500000)⟩⟩, .regular ⟨.polynomial 88,[14, 204, 35, 56, 41, 208, 74],⟨areaIndex (2,5,8),true,(86681/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(86681/500000)⟩, ⟨areaIndex (1,5,8),true,(98983/500000)⟩, ⟨areaIndex (1,4,5),true,(11073/62500)⟩,
   ⟨areaIndex (2,3,7),true,(25929/250000)⟩, ⟨areaIndex (3,5,7),true,(23531/125000)⟩, ⟨areaIndex (1,2,8),true,(102457/500000)⟩,
   ⟨areaIndex (0,8,9),true,(100141/500000)⟩, ⟨areaIndex (2,5,7),true,(65711/500000)⟩, ⟨areaIndex (1,7,9),true,(126063/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(42023/250000)⟩, ⟨areaIndex (0,1,7),true,(184049/1000000)⟩, ⟨areaIndex (4,7,9),true,(9169/40000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 67,[210, 1, 45, 209, 22, 205, 195],⟨areaIndex (5,8,9),true,(53909/500000)⟩⟩, .regular ⟨.polynomial 68,[3, 234, 241, 9, 249, 12, 75],⟨areaIndex (5,7,9),true,(7059/40000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 15, 228],⟨areaIndex (0,1,3),true,(207943/500000)⟩⟩, .regular ⟨.polynomial 89,[13, 236, 11],⟨areaIndex (0,1,9),true,(50389/125000)⟩⟩,
   .regular ⟨.polynomial 69,[16, 237, 70],⟨areaIndex (0,2,9),true,(345581/1000000)⟩⟩, .regular ⟨.polynomial 19,[14, 243, 24],⟨areaIndex (0,3,4),true,(8301/20000)⟩⟩,
   .regular ⟨.polynomial 20,[244, 12, 24],⟨areaIndex (0,4,9),true,(55167/125000)⟩⟩, .regular ⟨.polynomial 21,[12, 230, 222],⟨areaIndex (1,2,4),true,(195457/500000)⟩⟩,
   .regular ⟨.polynomial 24,[231, 22, 212],⟨areaIndex (1,4,7),true,(69201/200000)⟩⟩, .regular ⟨.polynomial 90,[0, 202, 20],⟨areaIndex (1,7,9),false,(12763/40000)⟩⟩,
   .regular ⟨.polynomial 91,[13, 17, 14],⟨areaIndex (2,3,5),true,(211693/500000)⟩⟩, .regular ⟨.polynomial 25,[14, 224, 62],⟨areaIndex (2,3,8),true,(166299/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(166299/500000)⟩, ⟨areaIndex (2,3,5),true,(211693/500000)⟩, ⟨areaIndex (1,7,9),false,(12763/40000)⟩,
   ⟨areaIndex (1,4,7),true,(69201/200000)⟩, ⟨areaIndex (1,2,4),true,(195457/500000)⟩, ⟨areaIndex (0,4,9),true,(55167/125000)⟩,
   ⟨areaIndex (0,3,4),true,(8301/20000)⟩, ⟨areaIndex (0,2,9),true,(345581/1000000)⟩, ⟨areaIndex (0,1,9),true,(50389/125000)⟩,
   ⟨areaIndex (0,1,3),true,(207943/500000)⟩, ⟨areaIndex (5,7,9),true,(7059/40000)⟩, ⟨areaIndex (5,8,9),true,(53909/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[227, 12, 217],⟨areaIndex (2,4,5),true,(179681/500000)⟩⟩, .regular ⟨.polynomial 72,[20, 79, 11],⟨areaIndex (2,5,9),true,(43407/100000)⟩⟩,
   .regular ⟨.polynomial 27,[33, 223, 219],⟨areaIndex (3,4,5),true,(169979/500000)⟩⟩, .regular ⟨.polynomial 73,[220, 33, 14],⟨areaIndex (4,5,9),true,(43609/125000)⟩⟩,
   .regular ⟨.polynomial 28,[10],⟨areaIndex (0,1,3),false,(11699/20000)⟩⟩, .regular ⟨.polynomial 28,[14],⟨areaIndex (0,3,4),false,(292057/500000)⟩⟩,
   .regular ⟨.polynomial 29,[64],⟨areaIndex (0,1,4),false,(66067/250000)⟩⟩, .regular ⟨.polynomial 29,[46],⟨areaIndex (1,3,4),false,(874849/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[7],⟨areaIndex (2,4,9),false,(320319/500000)⟩⟩, .regular ⟨.polynomial 75,[5],⟨areaIndex (2,5,9),false,(81391/125000)⟩⟩,
   .regular ⟨.polynomial 75,[8],⟨areaIndex (4,5,9),false,(56593/100000)⟩⟩, .support 31 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [20, 79] ⟨areaIndex (0,1,8),true,(76813/500000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(76813/500000)⟩, ⟨areaIndex (4,5,9),false,(56593/100000)⟩, ⟨areaIndex (2,5,9),false,(81391/125000)⟩,
   ⟨areaIndex (2,4,9),false,(320319/500000)⟩, ⟨areaIndex (1,3,4),false,(874849/1000000)⟩, ⟨areaIndex (0,1,4),false,(66067/250000)⟩,
   ⟨areaIndex (0,3,4),false,(292057/500000)⟩, ⟨areaIndex (0,1,3),false,(11699/20000)⟩, ⟨areaIndex (4,5,9),true,(43609/125000)⟩,
   ⟨areaIndex (3,4,5),true,(169979/500000)⟩, ⟨areaIndex (2,5,9),true,(43407/100000)⟩, ⟨areaIndex (2,4,5),true,(179681/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 92 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [63, 6] ⟨areaIndex (0,3,7),true,(147743/1000000)⟩, .regular ⟨.polynomial 32,[10],⟨areaIndex (2,3,5),false,(330021/500000)⟩⟩,
   .regular ⟨.polynomial 32,[15],⟨areaIndex (3,4,5),false,(288307/500000)⟩⟩, .regular ⟨.polynomial 33,[14],⟨areaIndex (2,3,4),false,(320319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[11, 254, 3, 38, 9, 10],⟨areaIndex (0,4,7),false,(410463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[12, 255, 4, 39, 56, 9],⟨areaIndex (1,4,7),false,(247449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[13, 256, 5, 40, 25, 259, 248],⟨areaIndex (2,7,9),true,(133157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[14, 257, 6, 41, 25, 77],⟨areaIndex (3,4,7),true,(125907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 236, 81, 270, 283, 24, 262],⟨areaIndex (1,2,8),true,(207949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, false⟩,[4, 237, 82, 271, 43, 24],⟨areaIndex (1,7,8),true,(35041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[5, 238, 83, 272, 30, 79, 42],⟨areaIndex (1,8,9),true,(208879/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[15, 3, 26, 261, 15],⟨areaIndex (3,4,7),false,(108961/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(108961/250000)⟩, ⟨areaIndex (1,8,9),true,(208879/500000)⟩, ⟨areaIndex (1,7,8),true,(35041/200000)⟩,
   ⟨areaIndex (1,2,8),true,(207949/1000000)⟩, ⟨areaIndex (3,4,7),true,(125907/500000)⟩, ⟨areaIndex (2,7,9),true,(133157/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(247449/500000)⟩, ⟨areaIndex (0,4,7),false,(410463/1000000)⟩, ⟨areaIndex (2,3,4),false,(320319/500000)⟩,
   ⟨areaIndex (3,4,5),false,(288307/500000)⟩, ⟨areaIndex (2,3,5),false,(330021/500000)⟩, ⟨areaIndex (0,3,7),true,(147743/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[16, 4, 27, 262, 229, 246],⟨areaIndex (4,7,9),false,(102189/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[7, 241, 3, 260, 34, 19, 12],⟨areaIndex (0,3,8),false,(64667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,7, true⟩,[8, 242, 4, 261, 48, 9],⟨areaIndex (0,7,8),false,(221611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[9, 243, 5, 262, 9],⟨areaIndex (1,7,8),false,(154449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[10, 244, 6, 263, 233, 30],⟨areaIndex (1,8,9),false,(309077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[11, 245, 7, 264, 87, 9],⟨areaIndex (3,4,8),true,(185577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[12, 246, 8, 265, 64, 252, 249],⟨areaIndex (3,8,9),true,(48987/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[13, 247, 9, 266, 88, 54],⟨areaIndex (4,8,9),true,(11141/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,7,9, true⟩,[14, 248, 10, 267, 52, 7],⟨areaIndex (7,8,9),false,(115721/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[238, 1, 10, 268, 293, 285, 73],⟨areaIndex (0,5,8),true,(27421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[18, 14, 262, 49, 20, 31],⟨areaIndex (3,5,7),false,(402331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[26, 58, 16, 263, 89, 42],⟨areaIndex (0,2,7),true,(2603/20000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(2603/20000)⟩, ⟨areaIndex (3,5,7),false,(402331/1000000)⟩, ⟨areaIndex (0,5,8),true,(27421/250000)⟩,
   ⟨areaIndex (7,8,9),false,(115721/500000)⟩, ⟨areaIndex (4,8,9),true,(11141/62500)⟩, ⟨areaIndex (3,8,9),true,(48987/500000)⟩,
   ⟨areaIndex (3,4,8),true,(185577/1000000)⟩, ⟨areaIndex (1,8,9),false,(309077/500000)⟩, ⟨areaIndex (1,7,8),false,(154449/500000)⟩,
   ⟨areaIndex (0,7,8),false,(221611/1000000)⟩, ⟨areaIndex (0,3,8),false,(64667/250000)⟩, ⟨areaIndex (4,7,9),false,(102189/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[27, 59, 17, 264, 35, 34],⟨areaIndex (2,5,7),true,(68853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[27, 47, 18, 0, 37, 258, 6],⟨areaIndex (3,7,8),true,(15899/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[23, 255, 259, 8, 25, 89, 79],⟨areaIndex (0,7,8),true,(185249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[24, 256, 260, 9, 67, 44, 79],⟨areaIndex (0,8,9),true,(103273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[25, 257, 261, 10, 259, 63, 50],⟨areaIndex (7,8,9),true,(35459/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[30, 52, 9, 258, 95, 84, 48],⟨areaIndex (0,2,8),true,(232271/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 258],⟨areaIndex (1,3,4),true,(18971/25000)⟩⟩, .regular ⟨.polynomial 36,[65, 30, 281],⟨areaIndex (0,1,3),true,(53099/125000)⟩⟩,
   .regular ⟨.polynomial 76,[8, 31, 59],⟨areaIndex (0,2,3),true,(381609/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 295, 272],⟨areaIndex (0,2,4),true,(418271/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 291, 27],⟨areaIndex (0,2,9),true,(356307/1000000)⟩⟩, .regular ⟨.polynomial 40,[68, 297, 17],⟨areaIndex (0,3,4),true,(446669/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(446669/1000000)⟩, ⟨areaIndex (0,2,9),true,(356307/1000000)⟩, ⟨areaIndex (0,2,4),true,(418271/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(381609/1000000)⟩, ⟨areaIndex (0,1,3),true,(53099/125000)⟩, ⟨areaIndex (1,3,4),true,(18971/25000)⟩,
   ⟨areaIndex (0,2,8),true,(232271/1000000)⟩, ⟨areaIndex (7,8,9),true,(35459/250000)⟩, ⟨areaIndex (0,8,9),true,(103273/500000)⟩,
   ⟨areaIndex (0,7,8),true,(185249/1000000)⟩, ⟨areaIndex (3,7,8),true,(15899/100000)⟩, ⟨areaIndex (2,5,7),true,(68853/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[298, 9, 264],⟨areaIndex (0,4,7),true,(371249/1000000)⟩⟩, .regular ⟨.polynomial 41,[32, 10, 265],⟨areaIndex (0,4,8),false,(66107/500000)⟩⟩,
   .regular ⟨.polynomial 42,[300, 10, 18],⟨areaIndex (0,4,9),true,(238901/500000)⟩⟩, .regular ⟨.polynomial 93,[30, 286, 278],⟨areaIndex (1,2,4),true,(393949/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[67, 280, 32],⟨areaIndex (2,3,4),true,(44853/100000)⟩⟩, .regular ⟨.polynomial 44,[68, 278, 15],⟨areaIndex (2,3,8),true,(177853/500000)⟩⟩,
   .regular ⟨.polynomial 47,[279, 35, 13],⟨areaIndex (2,8,9),true,(367993/1000000)⟩⟩, .regular ⟨.polynomial 0,[25, 276, 272],⟨areaIndex (3,4,5),true,(371577/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 308, 316, 8, 49],⟨areaIndex (0,3,5),true,(7667/25000)⟩⟩, .regular ⟨.polynomial 51,[317, 8, 79, 309, 50],⟨areaIndex (0,5,7),true,(195417/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[318, 7, 66, 310, 51],⟨areaIndex (0,5,9),true,(310007/1000000)⟩⟩, .regular ⟨.polynomial 79,[15, 73, 319, 16, 265],⟨areaIndex (0,1,4),true,(147279/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(147279/1000000)⟩, ⟨areaIndex (0,5,9),true,(310007/1000000)⟩, ⟨areaIndex (0,5,7),true,(195417/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(7667/25000)⟩, ⟨areaIndex (3,4,5),true,(371577/1000000)⟩, ⟨areaIndex (2,8,9),true,(367993/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(177853/500000)⟩, ⟨areaIndex (2,3,4),true,(44853/100000)⟩, ⟨areaIndex (1,2,4),true,(393949/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(238901/500000)⟩, ⟨areaIndex (0,4,8),false,(66107/500000)⟩, ⟨areaIndex (0,4,7),true,(371249/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 79,[53, 266, 320, 17, 16],⟨areaIndex (1,4,5),false,(56233/125000)⟩⟩, .regular ⟨.polynomial 1,[9, 95, 302, 18, 266],⟨areaIndex (1,2,3),true,(6577/50000)⟩⟩,
   .regular ⟨.polynomial 80,[18, 6, 5, 19, 56],⟨areaIndex (1,3,5),true,(668643/1000000)⟩⟩, .regular ⟨.polynomial 94,[15, 301, 50, 20, 58],⟨areaIndex (3,4,7),true,(131339/500000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 285, 7, 10, 50],⟨areaIndex (0,3,8),true,(109521/500000)⟩⟩, .regular ⟨.polynomial 53,[39, 51, 20, 286, 11],⟨areaIndex (0,3,5),false,(23763/62500)⟩⟩,
   .regular ⟨.polynomial 53,[40, 52, 21, 287, 9],⟨areaIndex (2,3,8),false,(110247/250000)⟩⟩, .regular ⟨.polynomial 95,[19, 288, 10, 37, 41],⟨areaIndex (3,4,5),true,(76123/200000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 290, 25, 298, 52],⟨areaIndex (1,3,9),true,(64627/500000)⟩⟩, .regular ⟨.polynomial 96,[9, 296, 23, 304, 19],⟨areaIndex (1,2,4),true,(39781/100000)⟩⟩,
   .regular ⟨.polynomial 97,[10, 286, 21, 305, 20],⟨areaIndex (1,4,7),true,(72947/200000)⟩⟩, .regular ⟨.polynomial 56,[28, 287, 306, 7, 53],⟨areaIndex (3,4,8),true,(191961/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(191961/1000000)⟩, ⟨areaIndex (1,4,7),true,(72947/200000)⟩, ⟨areaIndex (1,2,4),true,(39781/100000)⟩,
   ⟨areaIndex (1,3,9),true,(64627/500000)⟩, ⟨areaIndex (3,4,5),true,(76123/200000)⟩, ⟨areaIndex (2,3,8),false,(110247/250000)⟩,
   ⟨areaIndex (0,3,5),false,(23763/62500)⟩, ⟨areaIndex (0,3,8),true,(109521/500000)⟩, ⟨areaIndex (3,4,7),true,(131339/500000)⟩,
   ⟨areaIndex (1,3,5),true,(668643/1000000)⟩, ⟨areaIndex (1,2,3),true,(6577/50000)⟩, ⟨areaIndex (1,4,5),false,(56233/125000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 98,[332, 4, 324, 9, 6],⟨areaIndex (1,4,5),true,(256651/1000000)⟩⟩, .regular ⟨.polynomial 99,[60, 2, 24, 311, 49],⟨areaIndex (0,1,7),true,(40571/200000)⟩⟩,
   .regular ⟨.polynomial 100,[62, 290, 35, 309, 46],⟨areaIndex (0,4,8),true,(4081/40000)⟩⟩, .regular ⟨.polynomial 100,[63, 291, 36, 310, 25],⟨areaIndex (1,7,8),true,(119183/500000)⟩⟩,
   .regular ⟨.polynomial 101,[34, 297, 42, 22, 50],⟨areaIndex (2,5,8),true,(11717/50000)⟩⟩, .regular ⟨.polynomial 102,[2, 298, 43, 5, 51],⟨areaIndex (4,5,8),true,(118079/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[1, 47, 23, 299, 11],⟨areaIndex (5,8,9),true,(129669/1000000)⟩⟩, .regular ⟨.polynomial 104,[32, 0, 20, 24, 69],⟨areaIndex (0,8,9),true,(246161/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[325, 49, 0, 299, 47],⟨areaIndex (0,3,9),true,(138283/1000000)⟩⟩, .regular ⟨.polynomial 106,[11, 16, 308, 37, 316, 36, 75],⟨areaIndex (1,2,8),true,(277569/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[39, 327, 304, 8, 13, 33, 287],⟨areaIndex (0,3,7),true,(2401/15625)⟩⟩, .regular ⟨.polynomial 107,[5, 0, 304, 34, 11, 25, 56],⟨areaIndex (3,4,5),true,(406943/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(406943/1000000)⟩, ⟨areaIndex (0,3,7),true,(2401/15625)⟩, ⟨areaIndex (1,2,8),true,(277569/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(138283/1000000)⟩, ⟨areaIndex (0,8,9),true,(246161/1000000)⟩, ⟨areaIndex (5,8,9),true,(129669/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(118079/1000000)⟩, ⟨areaIndex (2,5,8),true,(11717/50000)⟩, ⟨areaIndex (1,7,8),true,(119183/500000)⟩,
   ⟨areaIndex (0,4,8),true,(4081/40000)⟩, ⟨areaIndex (0,1,7),true,(40571/200000)⟩, ⟨areaIndex (1,4,5),true,(256651/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 108,[31, 25, 0, 37, 83, 3, 70],⟨areaIndex (0,4,9),true,(505631/1000000)⟩⟩, .regular ⟨.polynomial 109,[306, 38, 8, 4, 31, 26, 71],⟨areaIndex (0,8,9),true,(133183/500000)⟩⟩,
   .regular ⟨.polynomial 110,[302, 42, 47, 43, 11, 324, 69],⟨areaIndex (1,3,8),true,(5773/12500)⟩⟩, .regular ⟨.polynomial 7,[38, 18, 332, 44, 2, 325, 82],⟨areaIndex (4,7,9),true,(283069/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[49, 19, 2, 326, 333, 1, 83],⟨areaIndex (7,8,9),true,(156709/1000000)⟩⟩, .regular ⟨.polynomial 84,[32, 316, 310, 43, 55, 36, 63],⟨areaIndex (2,4,5),true,(112709/250000)⟩⟩,
   .regular ⟨.polynomial 112,[46, 315, 328, 48, 7, 8, 23],⟨areaIndex (0,1,7),true,(29411/125000)⟩⟩, .regular ⟨.polynomial 113,[329, 36, 310, 9, 22, 316, 24],⟨areaIndex (1,7,9),true,(163401/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[16, 314, 3, 49, 0, 20, 63],⟨areaIndex (3,4,7),true,(139489/500000)⟩⟩, .regular ⟨.polynomial 86,[20, 10, 345, 331, 353, 0, 58],⟨areaIndex (0,1,4),true,(184007/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[0, 315, 346, 7, 354, 22, 68],⟨areaIndex (1,4,5),true,(15061/50000)⟩⟩, .regular ⟨.polynomial 87,[34, 69, 1, 316, 355, 23, 8],⟨areaIndex (0,4,5),false,(176253/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(176253/1000000)⟩, ⟨areaIndex (1,4,5),true,(15061/50000)⟩, ⟨areaIndex (0,1,4),true,(184007/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(139489/500000)⟩, ⟨areaIndex (1,7,9),true,(163401/1000000)⟩, ⟨areaIndex (0,1,7),true,(29411/125000)⟩,
   ⟨areaIndex (2,4,5),true,(112709/250000)⟩, ⟨areaIndex (7,8,9),true,(156709/1000000)⟩, ⟨areaIndex (4,7,9),true,(283069/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(5773/12500)⟩, ⟨areaIndex (0,8,9),true,(133183/500000)⟩, ⟨areaIndex (0,4,9),true,(505631/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 115,[39, 312, 317, 47, 62, 3, 70],⟨areaIndex (4,5,7),true,(181017/500000)⟩⟩, .regular ⟨.polynomial 116,[357, 313, 39, 332, 6, 19, 47],⟨areaIndex (1,5,7),true,(413007/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[3, 343, 350, 6, 358, 10, 91],⟨areaIndex (5,7,9),true,(263123/1000000)⟩⟩, .regular ⟨.polynomial 117,[46, 0, 15, 80, 9, 318, 85],⟨areaIndex (4,7,9),true,(40553/125000)⟩⟩,
   .regular ⟨.polynomial 118,[93, 360, 4],⟨areaIndex (1,4,5),false,(347521/1000000)⟩⟩, .regular ⟨.polynomial 119,[0, 3, 4],⟨areaIndex (1,4,7),true,(1336/3125)⟩⟩,
   .regular ⟨.polynomial 90,[307, 10, 2],⟨areaIndex (1,4,7),false,(5081/12500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(5081/12500)⟩, ⟨areaIndex (1,4,7),true,(1336/3125)⟩, ⟨areaIndex (1,4,5),false,(347521/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(40553/125000)⟩, ⟨areaIndex (5,7,9),true,(263123/1000000)⟩, ⟨areaIndex (1,5,7),true,(413007/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(181017/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (1,4,7)) (low := (1336/3125))
    (high := (5081/12500)) hb26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmpmStage0
