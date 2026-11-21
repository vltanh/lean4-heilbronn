module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(771307/1000000)), ((21139/200000),(474331/1000000)), ((512941/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((453411/1000000),(907/1000)), ((177871/1000000),(391343/500000)), ((39739/200000),(638769/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(279409/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,4),false,(428215561/500000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(835670396383/1000000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (428215561/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (835670396383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 9 3 4 5 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 5 0 2 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 1 2 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 1 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 9 0 1 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 8 0 1 3 4

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 1 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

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

def terms26 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms29 : SignedPoly := [((1),[(1,3,4),(0,1,3)]), ((-20164/15625),[(1,3,4)]), ((20164/15625),[(0,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation31 : Relation := .fan (0,1,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,4,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,4,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,3,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,4,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,4,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,8,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (4,5,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 4 2 3 5 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 3 7 0 1 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 7 2 3 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 5 8 0 3 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 7 9 0 2 3 4

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 9 2 3 4 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,3,7,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (3,4,7,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (3,5,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (4,5,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation61 : Relation := .fan (0,3,4) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,2,4) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,3,5) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,4,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 3 5 2 4 7 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 4 9 0 3 5 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 5 8 0 2 3 4

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,3,5,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def terms70 : SignedPoly := [((-1),[(0,2,4),(0,4,7)]), ((-1023/1000),[(0,2,4)]), ((1023/1000),[(0,2,7)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms71 : SignedPoly := [((-1),[(1,2,4),(1,4,7)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,7)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation72 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms76 : SignedPoly := [((1),[(2,4,5),(4,5,7)]), ((-1023/1000),[(2,4,5)]), ((-1023/1000),[(2,5,7)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation77 : Relation := .fan (2,3,5) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 3 1 2 4 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 3 1 4 7 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 1 7 0 3 4 5

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 4 7 0 3 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def terms83 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,9)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms84 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause84).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms84 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms84,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation85 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 1 3 4 5 7 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 4 0 1 3 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 4 7 1 2 3 9

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (0,2,3,7)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (2,3,7,8)

def clause94 : Clause := [(relation94.index facts false).getD []]

def terms95 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause95 : Clause := [(terms95.index facts).getD []]

theorem clause95_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause95).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms95 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms95,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms96 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause96 : Clause := [(terms96.index facts).getD []]

theorem clause96_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause96).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms96 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms96,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation97 : Relation := .fan (0,3,9) 7

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .fan (3,5,9) 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨3,0,1,7,9⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 0 7 3 5 8 9

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 1 3 0 4 7 8

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 1 8 2 3 4 9

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .six 3 5 1 7 8 9

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .six 3 8 0 1 4 5

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 4 8 2 5 7 9

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .six 7 9 0 3 5 8

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .affine (0,4,7,8)

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .affine (3,7,8,9)

def clause115 : Clause := [(relation115.index facts true).getD []]

def terms116 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause116 : Clause := [(terms116.index facts).getD []]

theorem clause116_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause116).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms116 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms116,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation117 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause124 : Clause := [(relation124.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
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
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   clause70_holds S hs,
   clause71_holds S hs,
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hs,
   clause76_holds S hs,
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   clause83_holds S hs,
   clause84_holds S hs,
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   clause95_holds S hs,
   clause96_holds S hs,
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   clause116_holds S hs,
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[40, 35, 39, 38, 3],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 1,[51, 37, 50, 39, 10],⟨areaIndex (3,4,7),true,(108283/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 21, 40, 29, 4],⟨areaIndex (1,3,9),true,(27081/250000)⟩⟩, .regular ⟨.polynomial 3,[60, 23, 49, 41, 11],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 28, 37, 35, 11],⟨areaIndex (3,4,8),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 5,[61, 25, 51, 42, 9],⟨areaIndex (0,3,5),true,(5503/50000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 20, 32, 23, 7],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 7,[21, 54, 24, 50, 2, 48, 8],⟨areaIndex (0,8,9),true,(4297/40000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 25, 32, 2, 52, 38, 9],⟨areaIndex (0,2,8),true,(128189/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 26, 33, 46, 42, 39, 10],⟨areaIndex (1,2,8),true,(176901/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 27, 22, 47, 43, 28, 11],⟨areaIndex (1,7,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 11,[69, 22, 47, 54, 60, 43, 11],⟨areaIndex (0,1,7),true,(56081/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(56081/500000)⟩, ⟨areaIndex (1,7,8),true,(125473/1000000)⟩, ⟨areaIndex (1,2,8),true,(176901/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(128189/1000000)⟩, ⟨areaIndex (0,8,9),true,(4297/40000)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩,
   ⟨areaIndex (0,3,5),true,(5503/50000)⟩, ⟨areaIndex (3,4,8),true,(116627/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩,
   ⟨areaIndex (1,3,9),true,(27081/250000)⟩, ⟨areaIndex (3,4,7),true,(108283/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 26, 50, 54, 69, 29, 20],⟨areaIndex (1,5,8),true,(118183/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 24, 51, 35, 53, 28, 15],⟨areaIndex (1,7,9),true,(23329/200000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 63, 50],⟨areaIndex (0,1,3),true,(149081/500000)⟩⟩, .regular ⟨.polynomial 15,[6, 59, 39],⟨areaIndex (0,2,4),true,(314189/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 60, 11],⟨areaIndex (0,3,4),true,(302627/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 9, 27],⟨areaIndex (0,4,9),true,(11737/40000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 51, 42],⟨areaIndex (1,2,4),true,(362901/1000000)⟩⟩, .regular ⟨.polynomial 19,[55, 8, 35],⟨areaIndex (1,3,8),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 9, 32],⟨areaIndex (1,4,7),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 21,[50, 46, 19],⟨areaIndex (2,3,4),true,(294283/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[46, 15, 36],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 23,[18, 40, 37],⟨areaIndex (3,4,5),true,(302627/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(302627/1000000)⟩, ⟨areaIndex (2,4,5),true,(37083/125000)⟩, ⟨areaIndex (2,3,4),true,(294283/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(311473/1000000)⟩, ⟨areaIndex (1,3,8),true,(311473/1000000)⟩, ⟨areaIndex (1,2,4),true,(362901/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(11737/40000)⟩, ⟨areaIndex (0,3,4),true,(302627/1000000)⟩, ⟨areaIndex (0,2,4),true,(314189/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(149081/500000)⟩, ⟨areaIndex (1,7,9),true,(23329/200000)⟩, ⟨areaIndex (1,5,8),true,(118183/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[7],⟨areaIndex (0,1,3),false,(697373/1000000)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (0,3,4),false,(350919/500000)⟩⟩,
   .regular ⟨.polynomial 25,[64],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 26,[40],⟨areaIndex (3,4,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (3,5,9),false,(57751/100000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[5, 66, 79, 18, 87, 36],⟨areaIndex (1,4,7),false,(320843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 67, 80, 19, 14, 69],⟨areaIndex (3,4,7),true,(132907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[7, 68, 81, 20, 74, 19, 49],⟨areaIndex (5,7,8),true,(48179/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[40, 57, 66, 23, 71, 11],⟨areaIndex (3,4,8),true,(118459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[41, 58, 67, 24, 20, 56, 45],⟨areaIndex (7,8,9),true,(47917/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[41, 3, 14, 71, 91, 29, 81],⟨areaIndex (0,5,7),true,(98941/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(98941/1000000)⟩, ⟨areaIndex (7,8,9),true,(47917/500000)⟩, ⟨areaIndex (3,4,8),true,(118459/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(48179/500000)⟩, ⟨areaIndex (3,4,7),true,(132907/1000000)⟩, ⟨areaIndex (1,4,7),false,(320843/500000)⟩,
   ⟨areaIndex (2,3,4),false,(87917/125000)⟩, ⟨areaIndex (3,5,9),false,(57751/100000)⟩, ⟨areaIndex (3,4,9),false,(601137/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(350919/500000)⟩, ⟨areaIndex (0,1,3),false,(697373/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[42, 2, 69, 16, 92, 30, 82],⟨areaIndex (0,5,8),true,(47387/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[6, 49, 26, 70, 75, 5],⟨areaIndex (3,4,8),true,(29961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[39, 52, 55, 0, 23, 95, 94],⟨areaIndex (0,1,8),true,(12769/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[40, 53, 56, 1, 93, 23, 91],⟨areaIndex (0,2,8),true,(157839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[41, 54, 57, 2, 89, 85, 4],⟨areaIndex (0,7,8),true,(123837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[42, 55, 58, 3, 88, 23, 82],⟨areaIndex (0,8,9),true,(154533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[43, 56, 59, 4, 72, 19],⟨areaIndex (2,5,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[44, 57, 60, 5, 15, 14],⟨areaIndex (3,8,9),false,(250283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[16, 55, 59, 12, 98, 28, 95],⟨areaIndex (0,2,7),true,(77997/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[17, 56, 60, 13, 73, 69, 66],⟨areaIndex (2,7,8),true,(4871/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[2, 11, 61, 62, 31, 7, 101],⟨areaIndex (0,1,7),true,(138723/1000000)⟩⟩, .support 29 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (20164/15625)⟩ [85, 22] ⟨areaIndex (0,3,4),true,(39871/125000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(39871/125000)⟩, ⟨areaIndex (0,1,7),true,(138723/1000000)⟩, ⟨areaIndex (2,7,8),true,(4871/40000)⟩,
   ⟨areaIndex (0,2,7),true,(77997/500000)⟩, ⟨areaIndex (3,8,9),false,(250283/500000)⟩, ⟨areaIndex (2,5,8),true,(28369/250000)⟩,
   ⟨areaIndex (0,8,9),true,(154533/1000000)⟩, ⟨areaIndex (0,7,8),true,(123837/1000000)⟩, ⟨areaIndex (0,2,8),true,(157839/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(12769/100000)⟩, ⟨areaIndex (3,4,8),true,(29961/250000)⟩, ⟨areaIndex (0,5,8),true,(47387/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 30 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [86, 20] ⟨areaIndex (1,4,9),true,(370721/1000000)⟩, .regular ⟨.polynomial 31,[2, 98, 85],⟨areaIndex (0,1,3),true,(324723/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 99, 79],⟨areaIndex (0,2,3),true,(170997/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 95, 75],⟨areaIndex (0,2,4),true,(343839/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[96, 11, 64],⟨areaIndex (0,4,7),true,(309837/1000000)⟩⟩, .regular ⟨.polynomial 35,[97, 11, 63],⟨areaIndex (0,4,9),true,(340533/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[83, 79, 22],⟨areaIndex (2,3,4),true,(318907/1000000)⟩⟩, .regular ⟨.polynomial 37,[84, 9, 71],⟨areaIndex (2,3,8),true,(12311/40000)⟩⟩,
   .regular ⟨.polynomial 38,[80, 13, 70],⟨areaIndex (2,4,5),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 39,[19, 74, 71],⟨areaIndex (3,4,5),true,(76461/250000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 73, 69],⟨areaIndex (3,4,9),true,(318907/1000000)⟩⟩, .regular ⟨.polynomial 41,[75, 74, 24],⟨areaIndex (3,8,9),true,(140917/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(140917/500000)⟩, ⟨areaIndex (3,4,9),true,(318907/1000000)⟩, ⟨areaIndex (3,4,5),true,(76461/250000)⟩,
   ⟨areaIndex (2,4,5),true,(74869/250000)⟩, ⟨areaIndex (2,3,8),true,(12311/40000)⟩, ⟨areaIndex (2,3,4),true,(318907/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(340533/1000000)⟩, ⟨areaIndex (0,4,7),true,(309837/1000000)⟩, ⟨areaIndex (0,2,4),true,(343839/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(170997/500000)⟩, ⟨areaIndex (0,1,3),true,(324723/1000000)⟩, ⟨areaIndex (1,4,9),true,(370721/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[74, 72, 27],⟨areaIndex (4,5,7),true,(141179/500000)⟩⟩, .regular ⟨.polynomial 43,[120, 107, 117, 9, 34],⟨areaIndex (0,2,5),true,(33191/250000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 108, 118, 14, 35],⟨areaIndex (0,3,5),true,(195631/1000000)⟩⟩, .regular ⟨.polynomial 45,[119, 10, 16, 109, 36],⟨areaIndex (0,5,7),true,(136327/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[120, 10, 119, 110, 37],⟨areaIndex (0,5,9),true,(1647/12500)⟩⟩, .regular ⟨.polynomial 47,[124, 61, 121, 46, 38],⟨areaIndex (1,2,5),true,(3599/25000)⟩⟩,
   .regular ⟨.polynomial 0,[47, 63, 105, 104, 69],⟨areaIndex (1,2,3),true,(58063/500000)⟩⟩, .regular ⟨.polynomial 1,[19, 103, 116, 105, 42],⟨areaIndex (3,4,7),true,(67543/500000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 8, 115, 85, 39],⟨areaIndex (0,3,8),true,(351/2500)⟩⟩, .regular ⟨.polynomial 2,[2, 10, 107, 96, 39],⟨areaIndex (1,3,9),true,(144419/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[127, 12, 116, 108, 44],⟨areaIndex (1,4,5),true,(6901/50000)⟩⟩, .regular ⟨.polynomial 4,[109, 95, 104, 16, 78],⟨areaIndex (3,4,8),true,(12141/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(12141/100000)⟩, ⟨areaIndex (1,4,5),true,(6901/50000)⟩, ⟨areaIndex (1,3,9),true,(144419/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(351/2500)⟩, ⟨areaIndex (3,4,7),true,(67543/500000)⟩, ⟨areaIndex (1,2,3),true,(58063/500000)⟩,
   ⟨areaIndex (1,2,5),true,(3599/25000)⟩, ⟨areaIndex (0,5,9),true,(1647/12500)⟩, ⟨areaIndex (0,5,7),true,(136327/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(195631/1000000)⟩, ⟨areaIndex (0,2,5),true,(33191/250000)⟩, ⟨areaIndex (4,5,7),true,(141179/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[99, 85, 95, 13, 43],⟨areaIndex (2,4,9),true,(24071/250000)⟩⟩, .regular ⟨.polynomial 50,[103, 117, 90, 21, 17, 119, 47],⟨areaIndex (2,5,8),true,(17683/125000)⟩⟩,
   .regular ⟨.polynomial 9,[55, 91, 98, 111, 107, 104, 75],⟨areaIndex (1,2,8),true,(190261/1000000)⟩⟩, .regular ⟨.polynomial 10,[54, 92, 87, 112, 108, 93, 76],⟨areaIndex (1,7,8),true,(32661/250000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 125, 122, 112, 132, 8, 49],⟨areaIndex (3,5,7),true,(111267/1000000)⟩⟩, .regular ⟨.polynomial 52,[107, 88, 100, 9, 104, 16, 48],⟨areaIndex (2,4,7),true,(2097/15625)⟩⟩,
   .regular ⟨.polynomial 11,[28, 89, 114, 24, 127, 29, 50],⟨areaIndex (0,1,7),true,(10017/62500)⟩⟩, .regular ⟨.polynomial 12,[29, 93, 117, 42, 136, 96, 53],⟨areaIndex (1,5,8),true,(150749/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 43, 26, 97, 127, 94, 54],⟨areaIndex (5,8,9),true,(62579/500000)⟩⟩, .regular ⟨.polynomial 54,[30, 92, 33, 103, 29, 96, 51],⟨areaIndex (0,7,9),true,(132861/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 93, 120, 104, 63, 97, 52],⟨areaIndex (1,7,9),true,(31021/200000)⟩⟩, .regular ⟨.polynomial 55,[25, 105, 26, 98, 113, 94, 53],⟨areaIndex (5,7,9),true,(135041/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(135041/1000000)⟩, ⟨areaIndex (1,7,9),true,(31021/200000)⟩, ⟨areaIndex (0,7,9),true,(132861/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(62579/500000)⟩, ⟨areaIndex (1,5,8),true,(150749/1000000)⟩, ⟨areaIndex (0,1,7),true,(10017/62500)⟩,
   ⟨areaIndex (2,4,7),true,(2097/15625)⟩, ⟨areaIndex (3,5,7),true,(111267/1000000)⟩, ⟨areaIndex (1,7,8),true,(32661/250000)⟩,
   ⟨areaIndex (1,2,8),true,(190261/1000000)⟩, ⟨areaIndex (2,5,8),true,(17683/125000)⟩, ⟨areaIndex (2,4,9),true,(24071/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[5, 133, 120],⟨areaIndex (0,1,3),true,(10821/31250)⟩⟩, .regular ⟨.polynomial 16,[16, 129, 13],⟨areaIndex (0,3,4),true,(35481/100000)⟩⟩,
   .regular ⟨.polynomial 56,[135, 4, 101],⟨areaIndex (0,3,9),true,(318861/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 120, 111],⟨areaIndex (1,2,4),true,(376261/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[124, 12, 104],⟨areaIndex (1,3,8),true,(79161/250000)⟩⟩, .regular ⟨.polynomial 20,[122, 13, 101],⟨areaIndex (1,4,7),true,(79161/250000)⟩⟩,
   .regular ⟨.polynomial 21,[119, 12, 22],⟨areaIndex (2,3,4),true,(181147/500000)⟩⟩, .regular ⟨.polynomial 22,[115, 17, 105],⟨areaIndex (2,4,5),true,(40933/125000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 109, 106],⟨areaIndex (3,4,5),true,(30741/100000)⟩⟩, .regular ⟨.polynomial 57,[25, 108, 104],⟨areaIndex (3,4,9),true,(160543/500000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 109, 10],⟨areaIndex (3,5,9),true,(84827/250000)⟩⟩, .regular ⟨.polynomial 59,[109, 105, 14],⟨areaIndex (4,5,9),true,(155579/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(155579/500000)⟩, ⟨areaIndex (3,5,9),true,(84827/250000)⟩, ⟨areaIndex (3,4,9),true,(160543/500000)⟩,
   ⟨areaIndex (3,4,5),true,(30741/100000)⟩, ⟨areaIndex (2,4,5),true,(40933/125000)⟩, ⟨areaIndex (2,3,4),true,(181147/500000)⟩,
   ⟨areaIndex (1,4,7),true,(79161/250000)⟩, ⟨areaIndex (1,3,8),true,(79161/250000)⟩, ⟨areaIndex (1,2,4),true,(376261/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(318861/1000000)⟩, ⟨areaIndex (0,3,4),true,(35481/100000)⟩, ⟨areaIndex (0,1,3),true,(10821/31250)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[10],⟨areaIndex (0,1,3),false,(64519/100000)⟩⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (0,3,4),false,(20429/31250)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (3,4,9),false,(568979/1000000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (4,5,9),false,(559051/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (3,5,9),false,(572727/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (3,4,5),false,(540829/1000000)⟩⟩,
   .support 60 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [139, 1] ⟨areaIndex (1,5,9),true,(91543/500000)⟩, .regular ⟨.polynomial 28,[11],⟨areaIndex (2,3,4),false,(84067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 140, 153, 25, 77, 6],⟨areaIndex (0,4,7),false,(163/320)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 141, 154, 26, 162, 111],⟨areaIndex (1,4,7),false,(310627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 142, 155, 27, 20, 144],⟨areaIndex (3,4,7),true,(151179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[10, 143, 156, 28, 70, 27, 124],⟨areaIndex (5,7,8),true,(101579/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(101579/1000000)⟩, ⟨areaIndex (3,4,7),true,(151179/1000000)⟩, ⟨areaIndex (1,4,7),false,(310627/500000)⟩,
   ⟨areaIndex (0,4,7),false,(163/320)⟩, ⟨areaIndex (2,3,4),false,(84067/125000)⟩, ⟨areaIndex (1,5,9),true,(91543/500000)⟩,
   ⟨areaIndex (3,4,5),false,(540829/1000000)⟩, ⟨areaIndex (3,5,9),false,(572727/1000000)⟩, ⟨areaIndex (4,5,9),false,(559051/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(568979/1000000)⟩, ⟨areaIndex (0,3,4),false,(20429/31250)⟩, ⟨areaIndex (0,1,3),false,(64519/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[115, 132, 141, 33, 146, 17],⟨areaIndex (3,4,8),true,(126611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[116, 133, 142, 34, 26, 131, 120],⟨areaIndex (7,8,9),true,(25111/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[116, 3, 20, 146, 149, 137, 37],⟨areaIndex (2,7,9),true,(93341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[117, 2, 144, 22, 167, 48, 157],⟨areaIndex (0,5,8),true,(12959/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[118, 3, 145, 23, 151, 139, 39],⟨areaIndex (2,8,9),true,(47081/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[11, 127, 130, 4, 62, 61, 51],⟨areaIndex (0,2,8),true,(102519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[12, 128, 131, 5, 163, 61, 50],⟨areaIndex (0,7,8),true,(140429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[13, 129, 132, 6, 28, 61, 50],⟨areaIndex (0,8,9),true,(199833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[14, 130, 133, 7, 17, 15],⟨areaIndex (3,8,9),false,(236799/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[18, 128, 132, 10, 66, 65, 168],⟨areaIndex (0,2,7),true,(87349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[19, 129, 133, 11, 51, 30, 157],⟨areaIndex (1,2,7),true,(143079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[20, 130, 134, 12, 63, 143, 6],⟨areaIndex (2,7,8),true,(128413/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(128413/1000000)⟩, ⟨areaIndex (1,2,7),true,(143079/1000000)⟩, ⟨areaIndex (0,2,7),true,(87349/500000)⟩,
   ⟨areaIndex (3,8,9),false,(236799/500000)⟩, ⟨areaIndex (0,8,9),true,(199833/1000000)⟩, ⟨areaIndex (0,7,8),true,(140429/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(102519/500000)⟩, ⟨areaIndex (2,8,9),true,(47081/500000)⟩, ⟨areaIndex (0,5,8),true,(12959/125000)⟩,
   ⟨areaIndex (2,7,9),true,(93341/1000000)⟩, ⟨areaIndex (7,8,9),true,(25111/250000)⟩, ⟨areaIndex (3,4,8),true,(126611/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[19, 36, 135, 43, 18, 20],⟨areaIndex (4,5,7),false,(57997/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[4, 11, 136, 137, 158, 41, 18],⟨areaIndex (1,5,7),true,(213347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[5, 12, 137, 138, 139, 21],⟨areaIndex (3,5,7),false,(320531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 15, 135, 137, 35, 57, 4],⟨areaIndex (1,2,8),true,(97153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[3, 16, 136, 138, 75, 21, 41],⟨areaIndex (1,8,9),true,(103959/500000)⟩⟩, .regular ⟨.polynomial 32,[7, 174, 154],⟨areaIndex (0,2,3),true,(180349/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 170, 150],⟨areaIndex (0,2,4),true,(195519/500000)⟩⟩, .regular ⟨.polynomial 61,[58, 171, 18],⟨areaIndex (0,3,4),true,(360011/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[172, 13, 140],⟨areaIndex (0,4,7),true,(326429/1000000)⟩⟩, .regular ⟨.polynomial 35,[173, 13, 139],⟨areaIndex (0,4,9),true,(385833/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 163, 154],⟨areaIndex (1,2,4),true,(190153/500000)⟩⟩, .regular ⟨.polynomial 63,[167, 9, 54],⟨areaIndex (1,3,5),true,(208807/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(208807/500000)⟩, ⟨areaIndex (1,2,4),true,(190153/500000)⟩, ⟨areaIndex (0,4,9),true,(385833/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(326429/1000000)⟩, ⟨areaIndex (0,3,4),true,(360011/1000000)⟩, ⟨areaIndex (0,2,4),true,(195519/500000)⟩,
   ⟨areaIndex (0,2,3),true,(180349/500000)⟩, ⟨areaIndex (1,8,9),true,(103959/500000)⟩, ⟨areaIndex (1,2,8),true,(97153/500000)⟩,
   ⟨areaIndex (3,5,7),false,(320531/1000000)⟩, ⟨areaIndex (1,5,7),true,(213347/1000000)⟩, ⟨areaIndex (4,5,7),false,(57997/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 64,[165, 7, 142],⟨areaIndex (1,4,9),true,(196959/500000)⟩⟩, .regular ⟨.polynomial 36,[162, 55, 26],⟨areaIndex (2,3,4),true,(378387/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[163, 14, 150],⟨areaIndex (2,3,8),true,(314413/1000000)⟩⟩, .regular ⟨.polynomial 39,[26, 152, 149],⟨areaIndex (3,4,5),true,(312611/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 151, 147],⟨areaIndex (3,4,9),true,(337179/1000000)⟩⟩, .regular ⟨.polynomial 43,[196, 183, 193, 10, 110],⟨areaIndex (0,2,5),true,(147109/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[53, 184, 194, 10, 111],⟨areaIndex (0,3,5),true,(107327/500000)⟩⟩, .regular ⟨.polynomial 45,[195, 10, 60, 185, 112],⟨areaIndex (0,5,7),true,(73959/500000)⟩⟩,
   .regular ⟨.polynomial 46,[196, 10, 195, 186, 113],⟨areaIndex (0,5,9),true,(145527/1000000)⟩⟩, .regular ⟨.polynomial 47,[200, 70, 197, 10, 114],⟨areaIndex (1,2,5),true,(15753/100000)⟩⟩,
   .regular ⟨.polynomial 65,[57, 71, 198, 180, 147],⟨areaIndex (0,1,4),true,(113449/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 73, 182, 181, 146],⟨areaIndex (1,2,3),true,(8349/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(8349/62500)⟩, ⟨areaIndex (0,1,4),true,(113449/1000000)⟩, ⟨areaIndex (1,2,5),true,(15753/100000)⟩,
   ⟨areaIndex (0,5,9),true,(145527/1000000)⟩, ⟨areaIndex (0,5,7),true,(73959/500000)⟩, ⟨areaIndex (0,3,5),true,(107327/500000)⟩,
   ⟨areaIndex (0,2,5),true,(147109/1000000)⟩, ⟨areaIndex (3,4,9),true,(337179/1000000)⟩, ⟨areaIndex (3,4,5),true,(312611/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(314413/1000000)⟩, ⟨areaIndex (2,3,4),true,(378387/1000000)⟩, ⟨areaIndex (1,4,9),true,(196959/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[16, 180, 193, 182, 47],⟨areaIndex (3,4,7),true,(18991/125000)⟩⟩, .regular ⟨.polynomial 2,[1, 8, 183, 172, 41],⟨areaIndex (1,3,9),true,(162941/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 10, 192, 184, 48],⟨areaIndex (1,4,5),true,(7649/50000)⟩⟩, .regular ⟨.polynomial 4,[185, 171, 180, 13, 154],⟨areaIndex (3,4,8),true,(6427/50000)⟩⟩,
   .regular ⟨.polynomial 49,[175, 52, 171, 11, 47],⟨areaIndex (2,4,9),true,(105277/1000000)⟩⟩, .regular ⟨.polynomial 9,[18, 166, 173, 17, 182, 179, 47],⟨areaIndex (1,2,8),true,(208737/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 167, 162, 18, 183, 73, 48],⟨areaIndex (1,7,8),true,(72697/500000)⟩⟩, .regular ⟨.polynomial 66,[162, 181, 40, 15, 2, 74, 50],⟨areaIndex (2,4,7),true,(27789/200000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 201, 198, 188, 208, 7, 29],⟨areaIndex (0,1,4),true,(2309/20000)⟩⟩, .regular ⟨.polynomial 51,[6, 202, 199, 189, 209, 8, 126],⟨areaIndex (3,5,7),true,(30233/250000)⟩⟩,
   .regular ⟨.polynomial 11,[69, 165, 190, 24, 203, 21, 55],⟨areaIndex (0,1,7),true,(184049/1000000)⟩⟩, .regular ⟨.polynomial 67,[16, 165, 172, 25, 43, 18, 55],⟨areaIndex (0,3,8),true,(8121/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(8121/50000)⟩, ⟨areaIndex (0,1,7),true,(184049/1000000)⟩, ⟨areaIndex (3,5,7),true,(30233/250000)⟩,
   ⟨areaIndex (0,1,4),true,(2309/20000)⟩, ⟨areaIndex (2,4,7),true,(27789/200000)⟩, ⟨areaIndex (1,7,8),true,(72697/500000)⟩,
   ⟨areaIndex (1,2,8),true,(208737/1000000)⟩, ⟨areaIndex (2,4,9),true,(105277/1000000)⟩, ⟨areaIndex (3,4,8),true,(6427/50000)⟩,
   ⟨areaIndex (1,4,5),true,(7649/50000)⟩, ⟨areaIndex (1,3,9),true,(162941/1000000)⟩, ⟨areaIndex (3,4,7),true,(18991/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[71, 170, 194, 44, 3, 173, 58],⟨areaIndex (1,5,8),true,(175743/1000000)⟩⟩, .regular ⟨.polynomial 68,[31, 171, 23, 45, 30, 174, 59],⟨areaIndex (2,5,8),true,(166949/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 46, 28, 175, 71, 172, 60],⟨areaIndex (5,8,9),true,(76861/500000)⟩⟩, .regular ⟨.polynomial 54,[33, 170, 31, 48, 32, 174, 55],⟨areaIndex (0,7,9),true,(153917/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 171, 198, 49, 29, 175, 56],⟨areaIndex (1,7,9),true,(83691/500000)⟩⟩, .regular ⟨.polynomial 55,[25, 50, 69, 176, 191, 172, 57],⟨areaIndex (5,7,9),true,(14619/100000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 211, 198],⟨areaIndex (0,1,3),true,(370049/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 207, 15],⟨areaIndex (0,3,4),true,(9599/25000)⟩⟩,
   .regular ⟨.polynomial 56,[213, 4, 179],⟨areaIndex (0,3,9),true,(339917/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 198, 189],⟨areaIndex (1,2,4),true,(394737/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[202, 44, 12],⟨areaIndex (1,3,5),true,(427279/1000000)⟩⟩, .regular ⟨.polynomial 19,[203, 16, 183],⟨areaIndex (1,3,8),true,(165697/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(165697/500000)⟩, ⟨areaIndex (1,3,5),true,(427279/1000000)⟩, ⟨areaIndex (1,2,4),true,(394737/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(339917/1000000)⟩, ⟨areaIndex (0,3,4),true,(9599/25000)⟩, ⟨areaIndex (0,1,3),true,(370049/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(14619/100000)⟩, ⟨areaIndex (1,7,9),true,(83691/500000)⟩, ⟨areaIndex (0,7,9),true,(153917/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(76861/500000)⟩, ⟨areaIndex (2,5,8),true,(166949/1000000)⟩, ⟨areaIndex (1,5,8),true,(175743/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[201, 17, 180],⟨areaIndex (1,4,7),true,(165697/500000)⟩⟩, .regular ⟨.polynomial 21,[198, 17, 24],⟨areaIndex (2,3,4),true,(383873/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[194, 12, 184],⟨areaIndex (2,4,5),true,(352949/1000000)⟩⟩, .regular ⟨.polynomial 23,[23, 188, 185],⟨areaIndex (3,4,5),true,(15727/50000)⟩⟩,
   .regular ⟨.polynomial 57,[27, 187, 183],⟨areaIndex (3,4,9),true,(42241/125000)⟩⟩, .regular ⟨.polynomial 58,[19, 188, 11],⟨areaIndex (3,5,9),true,(180061/500000)⟩⟩,
   .regular ⟨.polynomial 59,[188, 184, 15],⟨areaIndex (4,5,9),true,(169861/500000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (0,1,3),false,(15401/25000)⟩⟩,
   .regular ⟨.polynomial 24,[13],⟨areaIndex (0,3,4),false,(629951/1000000)⟩⟩, .regular ⟨.polynomial 25,[24],⟨areaIndex (1,3,4),false,(17691/20000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (3,4,9),false,(108083/200000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (4,5,9),false,(542209/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(542209/1000000)⟩, ⟨areaIndex (3,4,9),false,(108083/200000)⟩, ⟨areaIndex (1,3,4),false,(17691/20000)⟩,
   ⟨areaIndex (0,3,4),false,(629951/1000000)⟩, ⟨areaIndex (0,1,3),false,(15401/25000)⟩, ⟨areaIndex (4,5,9),true,(169861/500000)⟩,
   ⟨areaIndex (3,5,9),true,(180061/500000)⟩, ⟨areaIndex (3,4,9),true,(42241/125000)⟩, ⟨areaIndex (3,4,5),true,(15727/50000)⟩,
   ⟨areaIndex (2,4,5),true,(352949/1000000)⟩, ⟨areaIndex (2,3,4),true,(383873/1000000)⟩, ⟨areaIndex (1,4,7),true,(165697/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[8],⟨areaIndex (3,5,9),false,(565597/1000000)⟩⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (3,4,5),false,(104003/200000)⟩⟩,
   .support 70 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [55, 77] ⟨areaIndex (0,2,7),true,(196331/1000000)⟩, .support 60 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [16, 2] ⟨areaIndex (1,5,9),true,(47761/250000)⟩,
   .support 71 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [18, 78] ⟨areaIndex (1,2,7),true,(77509/500000)⟩, .regular ⟨.polynomial 28,[14],⟨areaIndex (2,3,4),false,(647051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[10, 222, 235, 31, 159, 9],⟨areaIndex (0,4,7),false,(242973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[11, 223, 236, 32, 34, 9],⟨areaIndex (1,4,7),false,(600051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[12, 224, 237, 33, 24, 226],⟨areaIndex (3,4,7),true,(162733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[13, 225, 238, 34, 77, 32, 206],⟨areaIndex (5,7,8),true,(53551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[14, 226, 239, 35, 49, 6, 9],⟨areaIndex (5,7,9),false,(344017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[198, 215, 224, 41, 229, 21],⟨areaIndex (3,4,8),true,(129197/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(129197/1000000)⟩, ⟨areaIndex (5,7,9),false,(344017/1000000)⟩, ⟨areaIndex (5,7,8),true,(53551/500000)⟩,
   ⟨areaIndex (3,4,7),true,(162733/1000000)⟩, ⟨areaIndex (1,4,7),false,(600051/1000000)⟩, ⟨areaIndex (0,4,7),false,(242973/500000)⟩,
   ⟨areaIndex (2,3,4),false,(647051/1000000)⟩, ⟨areaIndex (1,2,7),true,(77509/500000)⟩, ⟨areaIndex (1,5,9),true,(47761/250000)⟩,
   ⟨areaIndex (0,2,7),true,(196331/1000000)⟩, ⟨areaIndex (3,4,5),false,(104003/200000)⟩, ⟨areaIndex (3,5,9),false,(565597/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[199, 216, 225, 42, 31, 81, 203],⟨areaIndex (7,8,9),true,(25489/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[15, 4, 24, 229, 232, 220, 44],⟨areaIndex (2,7,9),true,(9429/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[16, 2, 227, 26, 250, 55, 240],⟨areaIndex (0,5,8),true,(10579/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[17, 3, 228, 27, 234, 222, 46],⟨areaIndex (2,8,9),true,(97599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[8, 208, 45, 229, 234, 7],⟨areaIndex (3,4,8),true,(66391/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[15, 211, 214, 0, 71, 70, 59],⟨areaIndex (0,2,8),true,(228931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[16, 212, 215, 1, 247, 69, 58],⟨areaIndex (0,7,8),true,(148769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[17, 213, 216, 2, 34, 69, 58],⟨areaIndex (0,8,9),true,(55817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[18, 214, 217, 3, 21, 19],⟨areaIndex (3,8,9),false,(229971/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[22, 212, 216, 12, 66, 225, 5],⟨areaIndex (2,7,8),true,(132487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[23, 213, 217, 13, 20, 22],⟨areaIndex (4,5,7),false,(445081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 10, 218, 219, 36, 46, 19],⟨areaIndex (1,5,7),true,(46919/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(46919/200000)⟩, ⟨areaIndex (4,5,7),false,(445081/1000000)⟩, ⟨areaIndex (2,7,8),true,(132487/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(229971/500000)⟩, ⟨areaIndex (0,8,9),true,(55817/250000)⟩, ⟨areaIndex (0,7,8),true,(148769/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(228931/1000000)⟩, ⟨areaIndex (3,4,8),true,(66391/500000)⟩, ⟨areaIndex (2,8,9),true,(97599/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(10579/100000)⟩, ⟨areaIndex (2,7,9),true,(9429/100000)⟩, ⟨areaIndex (7,8,9),true,(25489/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[3, 11, 219, 220, 221, 23],⟨areaIndex (3,5,7),false,(307053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 15, 217, 219, 39, 63, 20],⟨areaIndex (1,2,8),true,(213227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[3, 16, 218, 220, 73, 22, 45],⟨areaIndex (1,8,9),true,(113419/500000)⟩⟩, .regular ⟨.polynomial 32,[24, 256, 236],⟨areaIndex (0,2,3),true,(382331/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 252, 232],⟨areaIndex (0,2,4),true,(414931/1000000)⟩⟩, .regular ⟨.polynomial 61,[53, 253, 12],⟨areaIndex (0,3,4),true,(194101/500000)⟩⟩,
   .regular ⟨.polynomial 34,[254, 11, 222],⟨areaIndex (0,4,7),true,(334769/1000000)⟩⟩, .regular ⟨.polynomial 35,[255, 11, 221],⟨areaIndex (0,4,9),true,(102317/250000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 245, 236],⟨areaIndex (1,2,4),true,(399227/1000000)⟩⟩, .regular ⟨.polynomial 63,[249, 9, 59],⟨areaIndex (1,3,5),true,(448527/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[247, 7, 224],⟨areaIndex (1,4,9),true,(206419/500000)⟩⟩, .regular ⟨.polynomial 36,[244, 63, 26],⟨areaIndex (2,3,4),true,(197339/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(197339/500000)⟩, ⟨areaIndex (1,4,9),true,(206419/500000)⟩, ⟨areaIndex (1,3,5),true,(448527/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(399227/1000000)⟩, ⟨areaIndex (0,4,9),true,(102317/250000)⟩, ⟨areaIndex (0,4,7),true,(334769/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(194101/500000)⟩, ⟨areaIndex (0,2,4),true,(414931/1000000)⟩, ⟨areaIndex (0,2,3),true,(382331/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(113419/500000)⟩, ⟨areaIndex (1,2,8),true,(213227/1000000)⟩, ⟨areaIndex (3,5,7),false,(307053/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[245, 14, 232],⟨areaIndex (2,3,8),true,(318487/1000000)⟩⟩, .regular ⟨.polynomial 39,[20, 234, 231],⟨areaIndex (3,4,5),true,(159391/500000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 233, 229],⟨areaIndex (3,4,9),true,(348733/1000000)⟩⟩, .regular ⟨.polynomial 42,[233, 231, 29],⟨areaIndex (4,5,7),true,(146551/500000)⟩⟩,
   .regular ⟨.polynomial 43,[279, 266, 276, 11, 193],⟨areaIndex (0,2,5),true,(154371/1000000)⟩⟩, .regular ⟨.polynomial 44,[58, 267, 277, 11, 194],⟨areaIndex (0,3,5),true,(14403/62500)⟩⟩,
   .regular ⟨.polynomial 45,[278, 11, 67, 268, 195],⟨areaIndex (0,5,7),true,(157679/1000000)⟩⟩, .regular ⟨.polynomial 46,[279, 11, 278, 269, 196],⟨areaIndex (0,5,9),true,(3053/20000)⟩⟩,
   .regular ⟨.polynomial 47,[283, 77, 280, 11, 197],⟨areaIndex (1,2,5),true,(167827/1000000)⟩⟩, .regular ⟨.polynomial 65,[62, 78, 281, 263, 230],⟨areaIndex (0,1,4),true,(61177/500000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 80, 265, 264, 229],⟨areaIndex (1,2,3),true,(36227/250000)⟩⟩, .regular ⟨.polynomial 1,[17, 263, 276, 265, 51],⟨areaIndex (3,4,7),true,(163373/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(163373/1000000)⟩, ⟨areaIndex (1,2,3),true,(36227/250000)⟩, ⟨areaIndex (0,1,4),true,(61177/500000)⟩,
   ⟨areaIndex (1,2,5),true,(167827/1000000)⟩, ⟨areaIndex (0,5,9),true,(3053/20000)⟩, ⟨areaIndex (0,5,7),true,(157679/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(14403/62500)⟩, ⟨areaIndex (0,2,5),true,(154371/1000000)⟩, ⟨areaIndex (4,5,7),true,(146551/500000)⟩,
   ⟨areaIndex (3,4,9),true,(348733/1000000)⟩, ⟨areaIndex (3,4,5),true,(159391/500000)⟩, ⟨areaIndex (2,3,8),true,(318487/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 3,[2, 10, 274, 266, 51],⟨areaIndex (1,4,5),true,(164371/1000000)⟩⟩, .regular ⟨.polynomial 72,[267, 241, 262, 1, 41],⟨areaIndex (3,4,8),true,(132881/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[43, 39, 7, 241, 10],⟨areaIndex (0,7,9),false,(52033/100000)⟩⟩, .regular ⟨.polynomial 74,[254, 242, 37, 56, 40],⟨areaIndex (2,4,9),true,(59127/500000)⟩⟩,
   .regular ⟨.polynomial 9,[19, 249, 256, 18, 265, 262, 50],⟨areaIndex (1,2,8),true,(56501/250000)⟩⟩, .regular ⟨.polynomial 10,[64, 250, 245, 19, 266, 79, 51],⟨areaIndex (1,7,8),true,(161109/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[245, 264, 40, 16, 2, 80, 53],⟨areaIndex (2,4,7),true,(18353/125000)⟩⟩, .regular ⟨.polynomial 51,[6, 284, 281, 271, 291, 7, 30],⟨areaIndex (0,1,4),true,(63717/500000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 285, 282, 272, 292, 8, 209],⟨areaIndex (3,5,7),true,(127873/1000000)⟩⟩, .regular ⟨.polynomial 11,[74, 248, 273, 25, 286, 22, 58],⟨areaIndex (0,1,7),true,(205157/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 248, 255, 26, 43, 19, 58],⟨areaIndex (0,3,8),true,(35553/200000)⟩⟩, .regular ⟨.polynomial 12,[76, 253, 277, 44, 3, 256, 62],⟨areaIndex (1,5,8),true,(189989/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(189989/1000000)⟩, ⟨areaIndex (0,3,8),true,(35553/200000)⟩, ⟨areaIndex (0,1,7),true,(205157/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(127873/1000000)⟩, ⟨areaIndex (0,1,4),true,(63717/500000)⟩, ⟨areaIndex (2,4,7),true,(18353/125000)⟩,
   ⟨areaIndex (1,7,8),true,(161109/1000000)⟩, ⟨areaIndex (1,2,8),true,(56501/250000)⟩, ⟨areaIndex (2,4,9),true,(59127/500000)⟩,
   ⟨areaIndex (0,7,9),false,(52033/100000)⟩, ⟨areaIndex (3,4,8),true,(132881/1000000)⟩, ⟨areaIndex (1,4,5),true,(164371/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 68,[32, 254, 24, 45, 31, 257, 63],⟨areaIndex (2,5,8),true,(183979/1000000)⟩⟩, .regular ⟨.polynomial 53,[22, 46, 29, 258, 76, 255, 64],⟨areaIndex (5,8,9),true,(84583/500000)⟩⟩,
   .regular ⟨.polynomial 54,[34, 253, 32, 48, 33, 257, 56],⟨areaIndex (0,7,9),true,(171159/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 254, 281, 49, 30, 258, 57],⟨areaIndex (1,7,9),true,(179339/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 50, 73, 259, 274, 255, 58],⟨areaIndex (5,7,9),true,(156969/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 294, 281],⟨areaIndex (0,1,3),true,(391157/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 290, 16],⟨areaIndex (0,3,4),true,(201823/500000)⟩⟩, .regular ⟨.polynomial 56,[296, 4, 262],⟨areaIndex (0,3,9),true,(357159/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 281, 272],⟨areaIndex (1,2,4),true,(103001/250000)⟩⟩, .regular ⟨.polynomial 69,[285, 45, 12],⟨areaIndex (1,3,5),true,(113867/250000)⟩⟩,
   .regular ⟨.polynomial 19,[286, 16, 266],⟨areaIndex (1,3,8),true,(347109/1000000)⟩⟩, .regular ⟨.polynomial 20,[284, 17, 263],⟨areaIndex (1,4,7),true,(347109/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(347109/1000000)⟩, ⟨areaIndex (1,3,8),true,(347109/1000000)⟩, ⟨areaIndex (1,3,5),true,(113867/250000)⟩,
   ⟨areaIndex (1,2,4),true,(103001/250000)⟩, ⟨areaIndex (0,3,9),true,(357159/1000000)⟩, ⟨areaIndex (0,3,4),true,(201823/500000)⟩,
   ⟨areaIndex (0,1,3),true,(391157/1000000)⟩, ⟨areaIndex (5,7,9),true,(156969/1000000)⟩, ⟨areaIndex (1,7,9),true,(179339/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(171159/1000000)⟩, ⟨areaIndex (5,8,9),true,(84583/500000)⟩, ⟨areaIndex (2,5,8),true,(183979/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 21,[281, 17, 24],⟨areaIndex (2,3,4),true,(403197/1000000)⟩⟩, .regular ⟨.polynomial 22,[277, 12, 267],⟨areaIndex (2,4,5),true,(369979/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 271, 268],⟨areaIndex (3,4,5),true,(318881/1000000)⟩⟩, .regular ⟨.polynomial 57,[27, 270, 266],⟨areaIndex (3,4,9),true,(349373/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 271, 11],⟨areaIndex (3,5,9),true,(188921/500000)⟩⟩, .regular ⟨.polynomial 59,[271, 267, 15],⟨areaIndex (4,5,9),true,(177583/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (0,1,3),false,(298177/500000)⟩⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (0,3,4),false,(608843/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[24],⟨areaIndex (1,3,4),false,(436283/500000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (3,4,9),false,(524971/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (4,5,9),false,(132691/250000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (3,5,9),false,(70157/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(70157/125000)⟩, ⟨areaIndex (4,5,9),false,(132691/250000)⟩, ⟨areaIndex (3,4,9),false,(524971/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(436283/500000)⟩, ⟨areaIndex (0,3,4),false,(608843/1000000)⟩, ⟨areaIndex (0,1,3),false,(298177/500000)⟩,
   ⟨areaIndex (4,5,9),true,(177583/500000)⟩, ⟨areaIndex (3,5,9),true,(188921/500000)⟩, ⟨areaIndex (3,4,9),true,(349373/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(318881/1000000)⟩, ⟨areaIndex (2,4,5),true,(369979/1000000)⟩, ⟨areaIndex (2,3,4),true,(403197/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[7],⟨areaIndex (3,4,5),false,(100459/200000)⟩⟩, .support 75 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [27, 34] ⟨areaIndex (0,1,9),true,(100807/1000000)⟩,
   .support 70 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [57, 79] ⟨areaIndex (0,2,7),true,(21783/100000)⟩, .support 60 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [17, 3] ⟨areaIndex (1,5,9),true,(205581/1000000)⟩,
   .support 71 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [19, 80] ⟨areaIndex (1,2,7),true,(85169/500000)⟩, .support 76 ⟨areaIndex (2,4,5), areaIndex (4,5,7), areaIndex (2,5,7), (1023/1000)⟩ [15, 66] ⟨areaIndex (2,5,7),true,(20901/100000)⟩,
   .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(596803/1000000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,3,4),false,(630021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[13, 308, 321, 34, 245, 12],⟨areaIndex (0,4,7),false,(116667/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[14, 309, 322, 35, 37, 12],⟨areaIndex (1,4,7),false,(9071/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[15, 310, 323, 36, 65, 25, 2],⟨areaIndex (2,4,7),false,(152281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[16, 311, 324, 37, 28, 313],⟨areaIndex (3,4,7),true,(6847/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(6847/40000)⟩, ⟨areaIndex (2,4,7),false,(152281/500000)⟩, ⟨areaIndex (1,4,7),false,(9071/15625)⟩,
   ⟨areaIndex (0,4,7),false,(116667/250000)⟩, ⟨areaIndex (2,3,4),false,(630021/1000000)⟩, ⟨areaIndex (2,4,5),false,(596803/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(20901/100000)⟩, ⟨areaIndex (1,2,7),true,(85169/500000)⟩, ⟨areaIndex (1,5,9),true,(205581/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(21783/100000)⟩, ⟨areaIndex (0,1,9),true,(100807/1000000)⟩, ⟨areaIndex (3,4,5),false,(100459/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[17, 312, 325, 38, 81, 36, 293],⟨areaIndex (5,7,8),true,(110119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[18, 313, 326, 39, 53, 9, 13],⟨areaIndex (5,7,9),false,(165169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[285, 302, 311, 45, 34, 84, 289],⟨areaIndex (7,8,9),true,(103503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[18, 3, 27, 315, 318, 306, 47],⟨areaIndex (2,7,9),true,(95691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[19, 50, 313, 29, 336, 58, 326],⟨areaIndex (0,5,8),true,(107649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[20, 51, 314, 30, 320, 308, 49],⟨areaIndex (2,8,9),true,(51523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[8, 294, 48, 315, 36, 22, 331],⟨areaIndex (0,3,8),false,(336217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[9, 295, 49, 316, 321, 7],⟨areaIndex (3,4,8),true,(34649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[19, 298, 301, 0, 76, 75, 63],⟨areaIndex (0,2,8),true,(12241/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[20, 299, 302, 1, 334, 74, 62],⟨areaIndex (0,7,8),true,(15561/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[21, 300, 303, 2, 38, 74, 62],⟨areaIndex (0,8,9),true,(238027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[22, 301, 304, 3, 25, 23],⟨areaIndex (3,8,9),false,(225311/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(225311/500000)⟩, ⟨areaIndex (0,8,9),true,(238027/1000000)⟩, ⟨areaIndex (0,7,8),true,(15561/100000)⟩,
   ⟨areaIndex (0,2,8),true,(12241/50000)⟩, ⟨areaIndex (3,4,8),true,(34649/250000)⟩, ⟨areaIndex (0,3,8),false,(336217/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(51523/500000)⟩, ⟨areaIndex (0,5,8),true,(107649/1000000)⟩, ⟨areaIndex (2,7,9),true,(95691/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(103503/1000000)⟩, ⟨areaIndex (5,7,9),false,(165169/500000)⟩, ⟨areaIndex (5,7,8),true,(110119/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[26, 299, 303, 12, 71, 312, 6],⟨areaIndex (2,7,8),true,(136221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[27, 300, 304, 13, 24, 26],⟨areaIndex (4,5,7),false,(86339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[2, 11, 305, 306, 307, 26],⟨areaIndex (3,5,7),false,(74329/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 14, 303, 305, 42, 66, 22],⟨areaIndex (1,2,8),true,(230653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[2, 15, 304, 306, 77, 24, 48],⟨areaIndex (1,8,9),true,(122277/500000)⟩⟩, .regular ⟨.polynomial 32,[26, 342, 322],⟨areaIndex (0,2,3),true,(40383/100000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 338, 318],⟨areaIndex (0,2,4),true,(21541/50000)⟩⟩, .regular ⟨.polynomial 61,[56, 339, 11],⟨areaIndex (0,3,4),true,(409361/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[340, 10, 308],⟨areaIndex (0,4,7),true,(34161/100000)⟩⟩, .regular ⟨.polynomial 35,[341, 10, 307],⟨areaIndex (0,4,9),true,(424027/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 331, 322],⟨areaIndex (1,2,4),true,(416653/1000000)⟩⟩, .regular ⟨.polynomial 64,[332, 6, 309],⟨areaIndex (1,4,9),true,(215277/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(215277/500000)⟩, ⟨areaIndex (1,2,4),true,(416653/1000000)⟩, ⟨areaIndex (0,4,9),true,(424027/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(34161/100000)⟩, ⟨areaIndex (0,3,4),true,(409361/1000000)⟩, ⟨areaIndex (0,2,4),true,(21541/50000)⟩,
   ⟨areaIndex (0,2,3),true,(40383/100000)⟩, ⟨areaIndex (1,8,9),true,(122277/500000)⟩, ⟨areaIndex (1,2,8),true,(230653/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(74329/250000)⟩, ⟨areaIndex (4,5,7),false,(86339/200000)⟩, ⟨areaIndex (2,7,8),true,(136221/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 36,[329, 65, 24],⟨areaIndex (2,3,4),true,(410999/1000000)⟩⟩, .regular ⟨.polynomial 77,[330, 31, 64],⟨areaIndex (2,3,5),true,(429883/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[331, 13, 318],⟨areaIndex (2,3,8),true,(322221/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 320, 317],⟨areaIndex (3,4,5),true,(81149/250000)⟩⟩,
   .regular ⟨.polynomial 40,[28, 319, 315],⟨areaIndex (3,4,9),true,(14287/40000)⟩⟩, .regular ⟨.polynomial 41,[321, 320, 26],⟨areaIndex (3,8,9),true,(289503/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[320, 318, 29],⟨areaIndex (4,5,7),true,(296119/1000000)⟩⟩, .regular ⟨.polynomial 43,[366, 353, 363, 12, 280],⟨areaIndex (0,2,5),true,(199/1250)⟩⟩,
   .regular ⟨.polynomial 44,[62, 354, 364, 12, 281],⟨areaIndex (0,3,5),true,(121647/500000)⟩⟩, .regular ⟨.polynomial 45,[365, 12, 71, 355, 282],⟨areaIndex (0,5,7),true,(83087/500000)⟩⟩,
   .regular ⟨.polynomial 46,[366, 12, 44, 356, 283],⟨areaIndex (0,5,9),true,(39877/250000)⟩⟩, .regular ⟨.polynomial 65,[65, 82, 367, 349, 316],⟨areaIndex (0,1,4),true,(26023/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(26023/200000)⟩, ⟨areaIndex (0,5,9),true,(39877/250000)⟩, ⟨areaIndex (0,5,7),true,(83087/500000)⟩,
   ⟨areaIndex (0,3,5),true,(121647/500000)⟩, ⟨areaIndex (0,2,5),true,(199/1250)⟩, ⟨areaIndex (4,5,7),true,(296119/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(289503/1000000)⟩, ⟨areaIndex (3,4,9),true,(14287/40000)⟩, ⟨areaIndex (3,4,5),true,(81149/250000)⟩,
   ⟨areaIndex (2,3,8),true,(322221/1000000)⟩, ⟨areaIndex (2,3,5),true,(429883/1000000)⟩, ⟨areaIndex (2,3,4),true,(410999/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 1,[16, 348, 361, 350, 53],⟨areaIndex (3,4,7),true,(86033/500000)⟩⟩, .regular ⟨.polynomial 48,[4, 7, 65, 330, 49],⟨areaIndex (0,3,8),true,(7387/40000)⟩⟩,
   .regular ⟨.polynomial 48,[31, 50, 66, 331, 8],⟨areaIndex (0,3,5),false,(537087/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 11, 361, 353, 55],⟨areaIndex (1,4,5),true,(10961/62500)⟩⟩,
   .regular ⟨.polynomial 72,[354, 328, 349, 3, 42],⟨areaIndex (3,4,8),true,(138739/1000000)⟩⟩, .regular ⟨.polynomial 78,[42, 54, 63, 328, 10],⟨areaIndex (2,4,9),false,(429701/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[341, 329, 38, 60, 40],⟨areaIndex (2,4,9),true,(25813/200000)⟩⟩, .regular ⟨.polynomial 79,[20, 5, 343, 73, 352, 25, 59],⟨areaIndex (1,2,8),true,(61953/250000)⟩⟩,
   .regular ⟨.polynomial 80,[68, 6, 332, 74, 353, 369, 60],⟨areaIndex (1,7,8),true,(179239/1000000)⟩⟩, .regular ⟨.polynomial 81,[17, 83, 367, 357, 12, 69, 61],⟨areaIndex (1,5,7),true,(262287/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[333, 20, 42, 18, 3, 85, 58],⟨areaIndex (2,4,7),true,(77989/500000)⟩⟩, .regular ⟨.polynomial 51,[7, 372, 369, 359, 379, 10, 32],⟨areaIndex (0,1,4),true,(137769/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(137769/1000000)⟩, ⟨areaIndex (2,4,7),true,(77989/500000)⟩, ⟨areaIndex (1,5,7),true,(262287/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(179239/1000000)⟩, ⟨areaIndex (1,2,8),true,(61953/250000)⟩, ⟨areaIndex (2,4,9),true,(25813/200000)⟩,
   ⟨areaIndex (2,4,9),false,(429701/1000000)⟩, ⟨areaIndex (3,4,8),true,(138739/1000000)⟩, ⟨areaIndex (1,4,5),true,(10961/62500)⟩,
   ⟨areaIndex (0,3,5),false,(537087/1000000)⟩, ⟨areaIndex (0,3,8),true,(7387/40000)⟩, ⟨areaIndex (3,4,7),true,(86033/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[8, 373, 370, 360, 380, 11, 297],⟨areaIndex (3,5,7),true,(133859/1000000)⟩⟩, .regular ⟨.polynomial 82,[61, 52, 16, 336, 14, 12, 18],⟨areaIndex (0,3,9),false,(143083/200000)⟩⟩,
   .regular ⟨.polynomial 11,[80, 337, 362, 28, 375, 26, 64],⟨areaIndex (0,1,7),true,(44137/200000)⟩⟩, .regular ⟨.polynomial 67,[18, 337, 344, 29, 46, 22, 64],⟨areaIndex (0,3,8),true,(189369/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[82, 342, 366, 47, 4, 345, 68],⟨areaIndex (1,5,8),true,(101749/500000)⟩⟩, .regular ⟨.polynomial 68,[35, 343, 28, 48, 34, 346, 69],⟨areaIndex (2,5,8),true,(1251/6250)⟩⟩,
   .regular ⟨.polynomial 53,[25, 49, 32, 347, 82, 344, 70],⟨areaIndex (5,8,9),true,(45619/250000)⟩⟩, .regular ⟨.polynomial 54,[37, 342, 35, 51, 36, 346, 59],⟨areaIndex (0,7,9),true,(92691/500000)⟩⟩,
   .regular ⟨.polynomial 55,[28, 52, 78, 347, 30, 343, 60],⟨areaIndex (5,7,9),true,(41843/250000)⟩⟩, .regular ⟨.polynomial 14,[6, 382, 369],⟨areaIndex (0,1,3),true,(81337/200000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 378, 17],⟨areaIndex (0,3,4),true,(105277/250000)⟩⟩, .regular ⟨.polynomial 56,[384, 3, 350],⟨areaIndex (0,3,9),true,(185691/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(185691/500000)⟩, ⟨areaIndex (0,3,4),true,(105277/250000)⟩, ⟨areaIndex (0,1,3),true,(81337/200000)⟩,
   ⟨areaIndex (5,7,9),true,(41843/250000)⟩, ⟨areaIndex (0,7,9),true,(92691/500000)⟩, ⟨areaIndex (5,8,9),true,(45619/250000)⟩,
   ⟨areaIndex (2,5,8),true,(1251/6250)⟩, ⟨areaIndex (1,5,8),true,(101749/500000)⟩, ⟨areaIndex (0,3,8),true,(189369/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(44137/200000)⟩, ⟨areaIndex (0,3,9),false,(143083/200000)⟩, ⟨areaIndex (3,5,7),true,(133859/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 18,[16, 369, 360],⟨areaIndex (1,2,4),true,(108453/250000)⟩⟩, .regular ⟨.polynomial 69,[373, 15, 12],⟨areaIndex (1,3,5),true,(244573/500000)⟩⟩,
   .regular ⟨.polynomial 19,[374, 17, 354],⟨areaIndex (1,3,8),true,(365239/1000000)⟩⟩, .regular ⟨.polynomial 20,[372, 18, 351],⟨areaIndex (1,4,7),true,(365239/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[369, 17, 27],⟨areaIndex (2,3,4),true,(105261/250000)⟩⟩, .regular ⟨.polynomial 22,[365, 11, 355],⟨areaIndex (2,4,5),true,(4827/12500)⟩⟩,
   .regular ⟨.polynomial 23,[25, 359, 356],⟨areaIndex (3,4,5),true,(324739/1000000)⟩⟩, .regular ⟨.polynomial 57,[30, 358, 354],⟨areaIndex (3,4,9),true,(179033/500000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 359, 11],⟨areaIndex (3,5,9),true,(394231/1000000)⟩⟩, .regular ⟨.polynomial 59,[359, 355, 14],⟨areaIndex (4,5,9),true,(92119/250000)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (0,1,3),false,(144723/250000)⟩⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (0,3,4),false,(118663/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(118663/200000)⟩, ⟨areaIndex (0,1,3),false,(144723/250000)⟩, ⟨areaIndex (4,5,9),true,(92119/250000)⟩,
   ⟨areaIndex (3,5,9),true,(394231/1000000)⟩, ⟨areaIndex (3,4,9),true,(179033/500000)⟩, ⟨areaIndex (3,4,5),true,(324739/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(4827/12500)⟩, ⟨areaIndex (2,3,4),true,(105261/250000)⟩, ⟨areaIndex (1,4,7),true,(365239/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(365239/1000000)⟩, ⟨areaIndex (1,3,5),true,(244573/500000)⟩, ⟨areaIndex (1,2,4),true,(108453/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[24],⟨areaIndex (1,3,4),false,(862231/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (3,4,9),false,(511661/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (4,5,9),false,(522071/1000000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (3,5,9),false,(277699/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (3,4,5),false,(242953/500000)⟩⟩, .support 83 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 27] ⟨areaIndex (0,1,9),true,(122277/1000000)⟩,
   .support 84 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [17, 83] ⟨areaIndex (1,2,5),true,(45183/250000)⟩, .support 70 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [60, 82] ⟨areaIndex (0,2,7),true,(23429/100000)⟩,
   .support 60 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [18, 4] ⟨areaIndex (1,5,9),true,(223583/1000000)⟩, .support 71 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [20, 83] ⟨areaIndex (1,2,7),true,(187627/1000000)⟩,
   .support 76 ⟨areaIndex (2,4,5), areaIndex (4,5,7), areaIndex (2,5,7), (1023/1000)⟩ [16, 68] ⟨areaIndex (2,5,7),true,(55801/250000)⟩, .regular ⟨.polynomial 28,[18],⟨areaIndex (2,4,5),false,(144739/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(144739/250000)⟩, ⟨areaIndex (2,5,7),true,(55801/250000)⟩, ⟨areaIndex (1,2,7),true,(187627/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(223583/1000000)⟩, ⟨areaIndex (0,2,7),true,(23429/100000)⟩, ⟨areaIndex (1,2,5),true,(45183/250000)⟩,
   ⟨areaIndex (0,1,9),true,(122277/1000000)⟩, ⟨areaIndex (3,4,5),false,(242953/500000)⟩, ⟨areaIndex (3,5,9),false,(277699/500000)⟩,
   ⟨areaIndex (4,5,9),false,(522071/1000000)⟩, ⟨areaIndex (3,4,9),false,(511661/1000000)⟩, ⟨areaIndex (1,3,4),false,(862231/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 28,[18],⟨areaIndex (2,3,4),false,(7673/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[14, 397, 410, 34, 14],⟨areaIndex (0,1,7),false,(98223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[15, 398, 411, 35, 335, 14],⟨areaIndex (0,4,7),false,(451841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[16, 399, 412, 36, 39, 14],⟨areaIndex (1,4,7),false,(563061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[17, 400, 413, 37, 69, 27, 3],⟨areaIndex (2,4,7),false,(277707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[18, 401, 414, 38, 30, 403],⟨areaIndex (3,4,7),true,(22393/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[19, 402, 415, 39, 85, 37, 383],⟨areaIndex (5,7,8),true,(22621/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[20, 403, 416, 40, 56, 10, 15],⟨areaIndex (5,7,9),false,(315403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[19, 2, 28, 404, 407, 395, 49],⟨areaIndex (2,7,9),true,(96889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[20, 52, 402, 30, 425, 60, 415],⟨areaIndex (0,5,8),true,(10921/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[21, 53, 403, 31, 409, 397, 51],⟨areaIndex (2,8,9),true,(108277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[7, 383, 50, 404, 409, 5],⟨areaIndex (3,4,8),true,(28843/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(28843/200000)⟩, ⟨areaIndex (2,8,9),true,(108277/1000000)⟩, ⟨areaIndex (0,5,8),true,(10921/100000)⟩,
   ⟨areaIndex (2,7,9),true,(96889/1000000)⟩, ⟨areaIndex (5,7,9),false,(315403/1000000)⟩, ⟨areaIndex (5,7,8),true,(22621/200000)⟩,
   ⟨areaIndex (3,4,7),true,(22393/125000)⟩, ⟨areaIndex (2,4,7),false,(277707/1000000)⟩, ⟨areaIndex (1,4,7),false,(563061/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(451841/1000000)⟩, ⟨areaIndex (0,1,7),false,(98223/250000)⟩, ⟨areaIndex (2,3,4),false,(7673/12500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 386, 42, 396, 3, 383, 39],⟨areaIndex (7,8,9),true,(105571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[20, 387, 390, 1, 79, 78, 65],⟨areaIndex (0,2,8),true,(258007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[21, 388, 391, 2, 423, 77, 64],⟨areaIndex (0,7,8),true,(1623/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[22, 389, 392, 3, 39, 77, 64],⟨areaIndex (0,8,9),true,(250687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[23, 390, 393, 4, 26, 24],⟨areaIndex (3,8,9),false,(440727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[27, 388, 392, 11, 74, 401, 6],⟨areaIndex (2,7,8),true,(35003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[28, 389, 393, 12, 25, 27],⟨areaIndex (4,5,7),false,(210303/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[2, 6, 394, 395, 396, 27],⟨areaIndex (3,5,7),false,(142769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 13, 392, 394, 43, 25, 22],⟨areaIndex (1,2,8),true,(31289/125000)⟩⟩, .regular ⟨.polynomial 32,[25, 430, 410],⟨areaIndex (0,2,3),true,(42029/100000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 426, 406],⟨areaIndex (0,2,4),true,(444007/1000000)⟩⟩, .regular ⟨.polynomial 61,[55, 427, 11],⟨areaIndex (0,3,4),true,(53323/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(53323/125000)⟩, ⟨areaIndex (0,2,4),true,(444007/1000000)⟩, ⟨areaIndex (0,2,3),true,(42029/100000)⟩,
   ⟨areaIndex (1,2,8),true,(31289/125000)⟩, ⟨areaIndex (3,5,7),false,(142769/500000)⟩, ⟨areaIndex (4,5,7),false,(210303/500000)⟩,
   ⟨areaIndex (2,7,8),true,(35003/250000)⟩, ⟨areaIndex (3,8,9),false,(440727/1000000)⟩, ⟨areaIndex (0,8,9),true,(250687/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1623/10000)⟩, ⟨areaIndex (0,2,8),true,(258007/1000000)⟩, ⟨areaIndex (7,8,9),true,(105571/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 34,[428, 9, 396],⟨areaIndex (0,4,7),true,(3483/10000)⟩⟩, .regular ⟨.polynomial 35,[429, 9, 395],⟨areaIndex (0,4,9),true,(436687/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 419, 410],⟨areaIndex (1,2,4),true,(54539/125000)⟩⟩, .regular ⟨.polynomial 36,[416, 64, 21],⟨areaIndex (2,3,4),true,(214061/500000)⟩⟩,
   .regular ⟨.polynomial 77,[417, 29, 63],⟨areaIndex (2,3,5),true,(450063/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 406, 403],⟨areaIndex (3,4,5),true,(66043/200000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 405, 401],⟨areaIndex (3,4,9),true,(45643/125000)⟩⟩, .regular ⟨.polynomial 41,[407, 406, 18],⟨areaIndex (3,8,9),true,(291571/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[406, 404, 25],⟨areaIndex (4,5,7),true,(59821/200000)⟩⟩, .regular ⟨.polynomial 43,[452, 439, 449, 10, 366],⟨areaIndex (0,2,5),true,(20401/125000)⟩⟩,
   .regular ⟨.polynomial 44,[60, 440, 450, 10, 79],⟨areaIndex (0,1,4),true,(28857/200000)⟩⟩, .regular ⟨.polynomial 44,[61, 441, 451, 11, 368],⟨areaIndex (0,3,5),true,(3957/15625)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(3957/15625)⟩, ⟨areaIndex (0,1,4),true,(28857/200000)⟩, ⟨areaIndex (0,2,5),true,(20401/125000)⟩,
   ⟨areaIndex (4,5,7),true,(59821/200000)⟩, ⟨areaIndex (3,8,9),true,(291571/1000000)⟩, ⟨areaIndex (3,4,9),true,(45643/125000)⟩,
   ⟨areaIndex (3,4,5),true,(66043/200000)⟩, ⟨areaIndex (2,3,5),true,(450063/1000000)⟩, ⟨areaIndex (2,3,4),true,(214061/500000)⟩,
   ⟨areaIndex (1,2,4),true,(54539/125000)⟩, ⟨areaIndex (0,4,9),true,(436687/1000000)⟩, ⟨areaIndex (0,4,7),true,(3483/10000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[452, 11, 69, 442, 369],⟨areaIndex (0,5,7),true,(86463/500000)⟩⟩, .regular ⟨.polynomial 46,[453, 11, 43, 443, 370],⟨areaIndex (0,5,9),true,(169881/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[11, 425, 437, 10, 80],⟨areaIndex (1,2,3),true,(187089/1000000)⟩⟩, .regular ⟨.polynomial 86,[65, 9, 3, 437, 51],⟨areaIndex (1,3,5),true,(65321/125000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 436, 449, 438, 53],⟨areaIndex (3,4,7),true,(180023/1000000)⟩⟩, .regular ⟨.polynomial 48,[5, 9, 65, 418, 49],⟨areaIndex (0,3,8),true,(3049/15625)⟩⟩,
   .regular ⟨.polynomial 3,[7, 12, 448, 440, 54],⟨areaIndex (1,4,5),true,(37817/200000)⟩⟩, .regular ⟨.polynomial 72,[441, 415, 436, 2, 39],⟨areaIndex (3,4,8),true,(144361/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[39, 53, 62, 415, 11],⟨areaIndex (2,4,9),false,(72931/200000)⟩⟩, .regular ⟨.polynomial 87,[49, 441, 454, 47, 43],⟨areaIndex (2,3,7),true,(9987/100000)⟩⟩,
   .regular ⟨.polynomial 88,[0, 417, 37, 5, 41],⟨areaIndex (3,7,9),true,(96253/1000000)⟩⟩, .regular ⟨.polynomial 89,[48, 418, 38, 14, 39],⟨areaIndex (2,4,7),true,(2464/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(2464/15625)⟩, ⟨areaIndex (3,7,9),true,(96253/1000000)⟩, ⟨areaIndex (2,3,7),true,(9987/100000)⟩,
   ⟨areaIndex (2,4,9),false,(72931/200000)⟩, ⟨areaIndex (3,4,8),true,(144361/1000000)⟩, ⟨areaIndex (1,4,5),true,(37817/200000)⟩,
   ⟨areaIndex (0,3,8),true,(3049/15625)⟩, ⟨areaIndex (3,4,7),true,(180023/1000000)⟩, ⟨areaIndex (1,3,5),true,(65321/125000)⟩,
   ⟨areaIndex (1,2,3),true,(187089/1000000)⟩, ⟨areaIndex (0,5,9),true,(169881/1000000)⟩, ⟨areaIndex (0,5,7),true,(86463/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 74,[431, 419, 39, 62, 40],⟨areaIndex (2,4,9),true,(70307/500000)⟩⟩, .regular ⟨.polynomial 79,[22, 7, 433, 75, 442, 27, 61],⟨areaIndex (1,2,8),true,(68281/250000)⟩⟩,
   .regular ⟨.polynomial 80,[70, 8, 422, 76, 443, 459, 62],⟨areaIndex (1,7,8),true,(198447/1000000)⟩⟩, .regular ⟨.polynomial 90,[43, 62, 422, 11, 65, 447, 18],⟨areaIndex (1,3,9),false,(158041/250000)⟩⟩,
   .regular ⟨.polynomial 81,[22, 85, 458, 448, 16, 72, 64],⟨areaIndex (1,5,7),true,(146649/500000)⟩⟩, .regular ⟨.polynomial 91,[79, 5, 449, 30, 462, 26, 52],⟨areaIndex (0,1,7),true,(4757/20000)⟩⟩,
   .regular ⟨.polynomial 66,[425, 25, 45, 24, 5, 89, 62],⟨areaIndex (2,4,7),true,(166857/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 464, 461, 451, 471, 14, 35],⟨areaIndex (0,1,4),true,(150509/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 465, 462, 452, 472, 15, 389],⟨areaIndex (3,5,7),true,(35111/250000)⟩⟩, .regular ⟨.polynomial 82,[65, 54, 21, 428, 19, 16, 24],⟨areaIndex (0,3,9),false,(32901/50000)⟩⟩,
   .regular ⟨.polynomial 92,[19, 429, 445, 78, 457, 17, 53],⟨areaIndex (1,3,9),true,(245253/1000000)⟩⟩, .regular ⟨.polynomial 67,[23, 429, 436, 33, 49, 28, 68],⟨areaIndex (0,3,8),true,(39857/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(39857/200000)⟩, ⟨areaIndex (1,3,9),true,(245253/1000000)⟩, ⟨areaIndex (0,3,9),false,(32901/50000)⟩,
   ⟨areaIndex (3,5,7),true,(35111/250000)⟩, ⟨areaIndex (0,1,4),true,(150509/1000000)⟩, ⟨areaIndex (2,4,7),true,(166857/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(4757/20000)⟩, ⟨areaIndex (1,5,7),true,(146649/500000)⟩, ⟨areaIndex (1,3,9),false,(158041/250000)⟩,
   ⟨areaIndex (1,7,8),true,(198447/1000000)⟩, ⟨areaIndex (1,2,8),true,(68281/250000)⟩, ⟨areaIndex (2,4,9),true,(70307/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 12,[86, 434, 458, 50, 4, 437, 72],⟨areaIndex (1,5,8),true,(5377/25000)⟩⟩, .regular ⟨.polynomial 68,[39, 435, 33, 51, 38, 438, 73],⟨areaIndex (2,5,8),true,(107139/500000)⟩⟩,
   .regular ⟨.polynomial 53,[31, 52, 36, 439, 86, 436, 74],⟨areaIndex (5,8,9),true,(193873/1000000)⟩⟩, .regular ⟨.polynomial 54,[41, 434, 39, 54, 40, 16, 62],⟨areaIndex (0,7,9),true,(20063/100000)⟩⟩,
   .regular ⟨.polynomial 55,[34, 55, 82, 17, 35, 435, 63],⟨areaIndex (5,7,9),true,(9043/50000)⟩⟩, .regular ⟨.polynomial 14,[11, 474, 461],⟨areaIndex (0,1,3),true,(8477/20000)⟩⟩,
   .regular ⟨.polynomial 93,[70, 475, 20],⟨areaIndex (0,2,3),true,(10679/25000)⟩⟩, .regular ⟨.polynomial 16,[7, 471, 23],⟨areaIndex (0,3,4),true,(218323/500000)⟩⟩,
   .regular ⟨.polynomial 56,[477, 4, 21],⟨areaIndex (0,3,9),true,(389883/1000000)⟩⟩, .regular ⟨.polynomial 18,[19, 462, 453],⟨areaIndex (1,2,4),true,(114781/250000)⟩⟩,
   .regular ⟨.polynomial 69,[466, 17, 13],⟨areaIndex (1,3,5),true,(263371/500000)⟩⟩, .regular ⟨.polynomial 19,[467, 20, 447],⟨areaIndex (1,3,8),true,(384447/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(384447/1000000)⟩, ⟨areaIndex (1,3,5),true,(263371/500000)⟩, ⟨areaIndex (1,2,4),true,(114781/250000)⟩,
   ⟨areaIndex (0,3,9),true,(389883/1000000)⟩, ⟨areaIndex (0,3,4),true,(218323/500000)⟩, ⟨areaIndex (0,2,3),true,(10679/25000)⟩,
   ⟨areaIndex (0,1,3),true,(8477/20000)⟩, ⟨areaIndex (5,7,9),true,(9043/50000)⟩, ⟨areaIndex (0,7,9),true,(20063/100000)⟩,
   ⟨areaIndex (5,8,9),true,(193873/1000000)⟩, ⟨areaIndex (2,5,8),true,(107139/500000)⟩, ⟨areaIndex (1,5,8),true,(5377/25000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 20,[465, 21, 444],⟨areaIndex (1,4,7),true,(384447/1000000)⟩⟩, .regular ⟨.polynomial 21,[27, 18, 32],⟨areaIndex (2,3,4),true,(1787/4000)⟩⟩,
   .regular ⟨.polynomial 94,[28, 56, 450],⟨areaIndex (2,3,8),true,(166441/500000)⟩⟩, .regular ⟨.polynomial 22,[459, 13, 449],⟨areaIndex (2,4,5),true,(200139/500000)⟩⟩,
   .regular ⟨.polynomial 23,[32, 453, 450],⟨areaIndex (3,4,5),true,(330361/1000000)⟩⟩, .regular ⟨.polynomial 57,[36, 30, 448],⟨areaIndex (3,4,9),true,(92319/250000)⟩⟩,
   .regular ⟨.polynomial 58,[21, 31, 13],⟨areaIndex (3,5,9),true,(417557/1000000)⟩⟩, .regular ⟨.polynomial 59,[453, 449, 16],⟨areaIndex (4,5,9),true,(379873/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[12],⟨areaIndex (0,1,3),false,(281677/500000)⟩⟩, .regular ⟨.polynomial 24,[15],⟨areaIndex (0,3,4),false,(11523/20000)⟩⟩,
   .regular ⟨.polynomial 25,[26],⟨areaIndex (1,3,4),false,(849491/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (3,4,9),false,(62533/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(62533/125000)⟩, ⟨areaIndex (1,3,4),false,(849491/1000000)⟩, ⟨areaIndex (0,3,4),false,(11523/20000)⟩,
   ⟨areaIndex (0,1,3),false,(281677/500000)⟩, ⟨areaIndex (4,5,9),true,(379873/1000000)⟩, ⟨areaIndex (3,5,9),true,(417557/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(92319/250000)⟩, ⟨areaIndex (3,4,5),true,(330361/1000000)⟩, ⟨areaIndex (2,4,5),true,(200139/500000)⟩,
   ⟨areaIndex (2,3,8),true,(166441/500000)⟩, ⟨areaIndex (2,3,4),true,(1787/4000)⟩, ⟨areaIndex (1,4,7),true,(384447/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 26,[6],⟨areaIndex (4,5,9),false,(510861/1000000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (3,5,9),false,(34361/62500)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (3,4,5),false,(23129/50000)⟩⟩, .support 83 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 29] ⟨areaIndex (0,1,9),true,(75609/500000)⟩,
   .support 84 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [18, 88] ⟨areaIndex (1,2,5),true,(199287/1000000)⟩, .support 70 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [66, 86] ⟨areaIndex (0,2,7),true,(30987/125000)⟩,
   .support 60 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [19, 4] ⟨areaIndex (1,5,9),true,(121831/500000)⟩, .support 71 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [21, 87] ⟨areaIndex (1,2,7),true,(206421/1000000)⟩,
   .support 76 ⟨areaIndex (2,4,5), areaIndex (4,5,7), areaIndex (2,5,7), (1023/1000)⟩ [16, 73] ⟨areaIndex (2,5,7),true,(235703/1000000)⟩, .regular ⟨.polynomial 95,[16],⟨areaIndex (2,3,5),false,(669639/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20],⟨areaIndex (2,4,5),false,(2213/4000)⟩⟩, .regular ⟨.polynomial 28,[19],⟨areaIndex (2,3,4),false,(299861/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(299861/500000)⟩, ⟨areaIndex (2,4,5),false,(2213/4000)⟩, ⟨areaIndex (2,3,5),false,(669639/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(235703/1000000)⟩, ⟨areaIndex (1,2,7),true,(206421/1000000)⟩, ⟨areaIndex (1,5,9),true,(121831/500000)⟩,
   ⟨areaIndex (0,2,7),true,(30987/125000)⟩, ⟨areaIndex (1,2,5),true,(199287/1000000)⟩, ⟨areaIndex (0,1,9),true,(75609/500000)⟩,
   ⟨areaIndex (3,4,5),false,(23129/50000)⟩, ⟨areaIndex (3,5,9),false,(34361/62500)⟩, ⟨areaIndex (4,5,9),false,(510861/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[15, 492, 505, 42, 15],⟨areaIndex (0,1,7),false,(188677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[16, 493, 506, 43, 430, 15],⟨areaIndex (0,4,7),false,(436441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[17, 494, 507, 44, 42, 15],⟨areaIndex (1,4,7),false,(544173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[18, 495, 508, 45, 32, 60],⟨areaIndex (2,3,7),true,(101401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[19, 496, 509, 46, 77, 30, 4],⟨areaIndex (2,4,7),false,(15789/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[20, 497, 510, 47, 67, 12, 7],⟨areaIndex (2,5,7),false,(194353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[21, 498, 511, 48, 34, 500],⟨areaIndex (3,4,7),true,(3733/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,8, false⟩,[22, 499, 512, 49, 43, 31],⟨areaIndex (3,7,8),true,(24091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,9, true⟩,[23, 500, 513, 50, 35, 45],⟨areaIndex (3,7,9),true,(104849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[24, 501, 514, 51, 95, 44, 482],⟨areaIndex (5,7,8),true,(115829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[25, 502, 515, 52, 68, 15, 20],⟨areaIndex (5,7,9),false,(299991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[9, 479, 92, 511, 41, 505, 503],⟨areaIndex (1,3,8),true,(193497/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(193497/500000)⟩, ⟨areaIndex (5,7,9),false,(299991/1000000)⟩, ⟨areaIndex (5,7,8),true,(115829/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(104849/1000000)⟩, ⟨areaIndex (3,7,8),true,(24091/250000)⟩, ⟨areaIndex (3,4,7),true,(3733/20000)⟩,
   ⟨areaIndex (2,5,7),false,(194353/500000)⟩, ⟨areaIndex (2,4,7),false,(15789/62500)⟩, ⟨areaIndex (2,3,7),true,(101401/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(544173/1000000)⟩, ⟨areaIndex (0,4,7),false,(436441/1000000)⟩, ⟨areaIndex (0,1,7),false,(188677/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[25, 5, 35, 504, 507, 495, 59],⟨areaIndex (2,7,9),true,(24553/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[26, 65, 502, 1, 525, 73, 515],⟨areaIndex (0,5,8),true,(110543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[27, 66, 503, 2, 509, 497, 61],⟨areaIndex (2,8,9),true,(114691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[12, 483, 60, 504, 45, 29, 520],⟨areaIndex (0,3,8),false,(29089/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[13, 484, 61, 505, 510, 9],⟨areaIndex (3,4,8),true,(18813/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[18, 487, 51, 497, 4, 484, 48],⟨areaIndex (7,8,9),true,(21729/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[27, 488, 491, 1, 47, 91, 80],⟨areaIndex (0,2,8),true,(34091/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[28, 489, 492, 2, 524, 90, 78],⟨areaIndex (0,7,8),true,(170331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[29, 490, 493, 3, 47, 90, 78],⟨areaIndex (0,8,9),true,(267751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[30, 491, 494, 4, 33, 31],⟨areaIndex (3,8,9),false,(107323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[34, 489, 13, 15, 43, 502, 7],⟨areaIndex (2,7,8),true,(145687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[35, 490, 14, 16, 32, 34],⟨areaIndex (4,5,7),false,(6169/15625)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(6169/15625)⟩, ⟨areaIndex (2,7,8),true,(145687/1000000)⟩, ⟨areaIndex (3,8,9),false,(107323/250000)⟩,
   ⟨areaIndex (0,8,9),true,(267751/1000000)⟩, ⟨areaIndex (0,7,8),true,(170331/1000000)⟩, ⟨areaIndex (0,2,8),true,(34091/125000)⟩,
   ⟨areaIndex (7,8,9),true,(21729/200000)⟩, ⟨areaIndex (3,4,8),true,(18813/125000)⟩, ⟨areaIndex (0,3,8),false,(29089/100000)⟩,
   ⟨areaIndex (2,8,9),true,(114691/1000000)⟩, ⟨areaIndex (0,5,8),true,(110543/1000000)⟩, ⟨areaIndex (2,7,9),true,(24553/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[2, 6, 15, 16, 497, 34],⟨areaIndex (3,5,7),false,(5073/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 15, 493, 495, 51, 32, 29],⟨areaIndex (1,2,8),true,(277197/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[18, 494],⟨areaIndex (1,3,4),true,(348107/500000)⟩⟩, .regular ⟨.polynomial 32,[33, 532, 23],⟨areaIndex (0,2,3),true,(442297/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 528, 508],⟨areaIndex (0,2,4),true,(57341/125000)⟩⟩, .regular ⟨.polynomial 61,[65, 529, 12],⟨areaIndex (0,3,4),true,(442789/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[535, 62, 21],⟨areaIndex (0,3,9),true,(398479/1000000)⟩⟩, .regular ⟨.polynomial 34,[531, 11, 499],⟨areaIndex (0,4,7),true,(356331/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[532, 11, 498],⟨areaIndex (0,4,9),true,(453751/1000000)⟩⟩, .regular ⟨.polynomial 62,[7, 522, 513],⟨areaIndex (1,2,4),true,(463197/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 75, 27],⟨areaIndex (2,3,4),true,(113727/250000)⟩⟩, .regular ⟨.polynomial 77,[31, 38, 74],⟨areaIndex (2,3,5),true,(119387/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(119387/250000)⟩, ⟨areaIndex (2,3,4),true,(113727/250000)⟩, ⟨areaIndex (1,2,4),true,(463197/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(453751/1000000)⟩, ⟨areaIndex (0,4,7),true,(356331/1000000)⟩, ⟨areaIndex (0,3,9),true,(398479/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(442789/1000000)⟩, ⟨areaIndex (0,2,4),true,(57341/125000)⟩, ⟨areaIndex (0,2,3),true,(442297/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(348107/500000)⟩, ⟨areaIndex (1,2,8),true,(277197/1000000)⟩, ⟨areaIndex (3,5,7),false,(5073/20000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 39,[19, 509, 506],⟨areaIndex (3,4,5),true,(42063/125000)⟩⟩, .regular ⟨.polynomial 40,[30, 28, 504],⟨areaIndex (3,4,9),true,(384499/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[77, 29, 69],⟨areaIndex (3,5,9),true,(426153/1000000)⟩⟩, .regular ⟨.polynomial 41,[31, 30, 21],⟨areaIndex (3,8,9),true,(154929/500000)⟩⟩,
   .regular ⟨.polynomial 42,[510, 508, 30],⟨areaIndex (4,5,7),true,(301829/1000000)⟩⟩, .regular ⟨.polynomial 43,[556, 543, 553, 12, 470],⟨areaIndex (0,2,5),true,(83841/500000)⟩⟩,
   .regular ⟨.polynomial 44,[72, 544, 554, 12, 471],⟨areaIndex (0,3,5),true,(26339/100000)⟩⟩, .regular ⟨.polynomial 45,[555, 11, 85, 545, 472],⟨areaIndex (0,5,7),true,(22573/125000)⟩⟩,
   .regular ⟨.polynomial 46,[556, 11, 52, 546, 473],⟨areaIndex (0,5,9),true,(183863/1000000)⟩⟩, .regular ⟨.polynomial 85,[11, 528, 540, 10, 96],⟨areaIndex (1,2,3),true,(234149/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[76, 9, 3, 19, 60],⟨areaIndex (1,3,5),true,(56583/100000)⟩⟩, .regular ⟨.polynomial 1,[17, 539, 552, 20, 62],⟨areaIndex (3,4,7),true,(188029/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(188029/1000000)⟩, ⟨areaIndex (1,3,5),true,(56583/100000)⟩, ⟨areaIndex (1,2,3),true,(234149/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(183863/1000000)⟩, ⟨areaIndex (0,5,7),true,(22573/125000)⟩, ⟨areaIndex (0,3,5),true,(26339/100000)⟩,
   ⟨areaIndex (0,2,5),true,(83841/500000)⟩, ⟨areaIndex (4,5,7),true,(301829/1000000)⟩, ⟨areaIndex (3,8,9),true,(154929/500000)⟩,
   ⟨areaIndex (3,5,9),true,(426153/1000000)⟩, ⟨areaIndex (3,4,9),true,(384499/1000000)⟩, ⟨areaIndex (3,4,5),true,(42063/125000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 99,[553, 85, 17, 540, 63],⟨areaIndex (3,7,9),true,(106269/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 9, 18, 522, 59],⟨areaIndex (0,3,8),true,(43171/200000)⟩⟩,
   .regular ⟨.polynomial 48,[34, 60, 19, 523, 10],⟨areaIndex (0,3,5),false,(396523/1000000)⟩⟩, .regular ⟨.polynomial 100,[90, 11, 524, 2, 61],⟨areaIndex (3,7,8),true,(97131/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[25, 520, 541, 4, 49],⟨areaIndex (3,4,8),true,(75559/500000)⟩⟩, .regular ⟨.polynomial 78,[48, 64, 73, 520, 12],⟨areaIndex (2,4,9),false,(60849/200000)⟩⟩,
   .regular ⟨.polynomial 5,[566, 17, 556, 7, 3],⟨areaIndex (1,4,5),true,(13227/62500)⟩⟩, .regular ⟨.polynomial 87,[61, 547, 560, 59, 54],⟨areaIndex (2,3,7),true,(111967/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[62, 15, 12, 97, 54],⟨areaIndex (2,5,7),true,(60119/250000)⟩⟩, .regular ⟨.polynomial 102,[63, 524, 25, 44, 52],⟨areaIndex (0,7,9),true,(229789/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[563, 17, 14, 10, 56],⟨areaIndex (3,5,7),true,(28423/200000)⟩⟩, .regular ⟨.polynomial 104,[63, 526, 82, 46, 54],⟨areaIndex (1,7,9),true,(225451/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(225451/1000000)⟩, ⟨areaIndex (3,5,7),true,(28423/200000)⟩, ⟨areaIndex (0,7,9),true,(229789/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(60119/250000)⟩, ⟨areaIndex (2,3,7),true,(111967/1000000)⟩, ⟨areaIndex (1,4,5),true,(13227/62500)⟩,
   ⟨areaIndex (2,4,9),false,(60849/200000)⟩, ⟨areaIndex (3,4,8),true,(75559/500000)⟩, ⟨areaIndex (3,7,8),true,(97131/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(396523/1000000)⟩, ⟨areaIndex (0,3,8),true,(43171/200000)⟩, ⟨areaIndex (3,7,9),true,(106269/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 88,[4, 527, 47, 12, 55],⟨areaIndex (3,7,9),true,(57159/500000)⟩⟩, .regular ⟨.polynomial 89,[4, 528, 48, 20, 50],⟨areaIndex (2,4,7),true,(173363/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[5, 529, 49, 21, 57],⟨areaIndex (5,7,9),true,(205869/1000000)⟩⟩, .regular ⟨.polynomial 105,[49, 23, 42, 536, 47],⟨areaIndex (5,8,9),true,(203353/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[559, 25, 69, 547, 108],⟨areaIndex (2,5,9),true,(49269/500000)⟩⟩, .regular ⟨.polynomial 74,[0, 532, 52, 81, 54],⟨areaIndex (2,4,9),true,(154911/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[32, 16, 546, 96, 555, 38, 80],⟨areaIndex (1,2,8),true,(313347/1000000)⟩⟩, .regular ⟨.polynomial 107,[540, 9, 3, 572, 27, 23, 77],⟨areaIndex (0,7,8),true,(21881/125000)⟩⟩,
   .regular ⟨.polynomial 108,[536, 98, 0, 41, 568, 560, 66],⟨areaIndex (1,3,8),true,(97343/250000)⟩⟩, .regular ⟨.polynomial 109,[31, 2, 3, 0, 552, 558, 69],⟨areaIndex (1,8,9),true,(157947/500000)⟩⟩,
   .regular ⟨.polynomial 91,[100, 8, 562, 41, 575, 36, 70],⟨areaIndex (0,1,7),true,(265487/1000000)⟩⟩, .regular ⟨.polynomial 110,[53, 24, 1, 12, 11, 544, 81],⟨areaIndex (1,7,8),true,(57903/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(57903/250000)⟩, ⟨areaIndex (0,1,7),true,(265487/1000000)⟩, ⟨areaIndex (1,8,9),true,(157947/500000)⟩,
   ⟨areaIndex (1,3,8),true,(97343/250000)⟩, ⟨areaIndex (0,7,8),true,(21881/125000)⟩, ⟨areaIndex (1,2,8),true,(313347/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(154911/1000000)⟩, ⟨areaIndex (2,5,9),true,(49269/500000)⟩, ⟨areaIndex (5,8,9),true,(203353/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(205869/1000000)⟩, ⟨areaIndex (2,4,7),true,(173363/1000000)⟩, ⟨areaIndex (3,7,9),true,(57159/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 66,[539, 36, 59, 35, 6, 13, 82],⟨areaIndex (2,4,7),true,(90469/500000)⟩⟩, .regular ⟨.polynomial 51,[18, 578, 575, 565, 585, 25, 48],⟨areaIndex (0,1,4),true,(22579/125000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 579, 576, 566, 586, 26, 503],⟨areaIndex (3,5,7),true,(14973/100000)⟩⟩, .regular ⟨.polynomial 111,[1, 548, 577, 6, 587, 22, 59],⟨areaIndex (1,4,5),true,(57637/250000)⟩⟩,
   .regular ⟨.polynomial 82,[86, 74, 33, 543, 31, 28, 35],⟨areaIndex (0,3,9),false,(599273/1000000)⟩⟩, .regular ⟨.polynomial 92,[31, 544, 560, 100, 572, 29, 72],⟨areaIndex (1,3,9),true,(296947/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[15, 558, 65, 548, 13, 546, 72],⟨areaIndex (4,8,9),true,(12041/125000)⟩⟩, .regular ⟨.polynomial 12,[109, 549, 52, 65, 5, 552, 93],⟨areaIndex (1,5,8),true,(14447/62500)⟩⟩,
   .regular ⟨.polynomial 68,[52, 550, 45, 66, 51, 553, 94],⟨areaIndex (2,5,8),true,(232721/1000000)⟩⟩, .regular ⟨.polynomial 53,[43, 67, 48, 554, 50, 551, 95],⟨areaIndex (5,8,9),true,(42267/200000)⟩⟩,
   .regular ⟨.polynomial 113,[39, 64, 555, 24, 68, 21, 66],⟨areaIndex (5,7,9),true,(107641/500000)⟩⟩, .regular ⟨.polynomial 14,[12, 588, 575],⟨areaIndex (0,1,3),true,(451487/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(451487/1000000)⟩, ⟨areaIndex (5,7,9),true,(107641/500000)⟩, ⟨areaIndex (5,8,9),true,(42267/200000)⟩,
   ⟨areaIndex (2,5,8),true,(232721/1000000)⟩, ⟨areaIndex (1,5,8),true,(14447/62500)⟩, ⟨areaIndex (4,8,9),true,(12041/125000)⟩,
   ⟨areaIndex (1,3,9),true,(296947/1000000)⟩, ⟨areaIndex (0,3,9),false,(599273/1000000)⟩, ⟨areaIndex (1,4,5),true,(57637/250000)⟩,
   ⟨areaIndex (3,5,7),true,(14973/100000)⟩, ⟨areaIndex (0,1,4),true,(22579/125000)⟩, ⟨areaIndex (2,4,7),true,(90469/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 93,[90, 589, 28],⟨areaIndex (0,2,3),true,(452863/1000000)⟩⟩, .regular ⟨.polynomial 16,[35, 585, 32],⟨areaIndex (0,3,4),true,(459973/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[591, 28, 25],⟨areaIndex (0,3,9),true,(437107/1000000)⟩⟩, .regular ⟨.polynomial 114,[587, 19, 555],⟨areaIndex (0,4,7),true,(45131/125000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 577, 568],⟨areaIndex (1,2,4),true,(499347/1000000)⟩⟩, .regular ⟨.polynomial 20,[578, 17, 557],⟨areaIndex (1,4,7),true,(104403/250000)⟩⟩,
   .regular ⟨.polynomial 21,[34, 17, 42],⟨areaIndex (2,3,4),true,(240467/500000)⟩⟩, .regular ⟨.polynomial 94,[35, 68, 39],⟨areaIndex (2,3,8),true,(70957/200000)⟩⟩,
   .regular ⟨.polynomial 23,[39, 565, 562],⟨areaIndex (3,4,5),true,(168559/500000)⟩⟩, .regular ⟨.polynomial 57,[45, 32, 560],⟨areaIndex (3,4,9),true,(395347/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 33, 11],⟨areaIndex (3,5,9),true,(47933/100000)⟩⟩, .regular ⟨.polynomial 115,[43, 34, 77],⟨areaIndex (3,8,9),true,(160047/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(160047/500000)⟩, ⟨areaIndex (3,5,9),true,(47933/100000)⟩, ⟨areaIndex (3,4,9),true,(395347/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(168559/500000)⟩, ⟨areaIndex (2,3,8),true,(70957/200000)⟩, ⟨areaIndex (2,3,4),true,(240467/500000)⟩,
   ⟨areaIndex (1,4,7),true,(104403/250000)⟩, ⟨areaIndex (1,2,4),true,(499347/1000000)⟩, ⟨areaIndex (0,4,7),true,(45131/125000)⟩,
   ⟨areaIndex (0,3,9),true,(437107/1000000)⟩, ⟨areaIndex (0,3,4),true,(459973/1000000)⟩, ⟨areaIndex (0,2,3),true,(452863/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 59,[566, 17, 14],⟨areaIndex (4,5,9),true,(400663/1000000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (0,1,3),false,(540027/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14],⟨areaIndex (0,3,4),false,(548513/1000000)⟩⟩, .regular ⟨.polynomial 25,[72],⟨areaIndex (0,1,4),false,(151893/500000)⟩⟩,
   .regular ⟨.polynomial 25,[26],⟨areaIndex (1,3,4),false,(102421/125000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (3,4,9),false,(239737/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (4,5,9),false,(48479/100000)⟩⟩, .regular ⟨.polynomial 27,[10],⟨areaIndex (3,5,9),false,(543019/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (3,4,5),false,(400807/1000000)⟩⟩, .support 83 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 28] ⟨areaIndex (0,1,9),true,(93503/500000)⟩,
   .support 71 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [17, 103] ⟨areaIndex (1,2,7),true,(9349/40000)⟩, .regular ⟨.polynomial 116,[61],⟨areaIndex (1,2,5),true,(234149/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(234149/1000000)⟩, ⟨areaIndex (1,2,7),true,(9349/40000)⟩, ⟨areaIndex (0,1,9),true,(93503/500000)⟩,
   ⟨areaIndex (3,4,5),false,(400807/1000000)⟩, ⟨areaIndex (3,5,9),false,(543019/1000000)⟩, ⟨areaIndex (4,5,9),false,(48479/100000)⟩,
   ⟨areaIndex (3,4,9),false,(239737/500000)⟩, ⟨areaIndex (1,3,4),false,(102421/125000)⟩, ⟨areaIndex (0,1,4),false,(151893/500000)⟩,
   ⟨areaIndex (0,3,4),false,(548513/1000000)⟩, ⟨areaIndex (0,1,3),false,(540027/1000000)⟩, ⟨areaIndex (4,5,9),true,(400663/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 95,[15],⟨areaIndex (2,3,5),false,(331441/500000)⟩⟩, .regular ⟨.polynomial 28,[18],⟨areaIndex (2,4,5),false,(259533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[12, 602, 615, 39, 10, 11],⟨areaIndex (0,4,7),false,(411907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[13, 603, 616, 40, 37, 10],⟨areaIndex (1,4,7),false,(506049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[14, 604, 617, 41, 27, 66],⟨areaIndex (2,3,7),true,(14789/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[15, 605, 618, 42, 27, 86],⟨areaIndex (3,4,7),true,(199111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,9, true⟩,[16, 606, 619, 43, 27, 36],⟨areaIndex (3,7,9),true,(63207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[17, 607, 620, 44, 101, 35, 588],⟨areaIndex (5,7,8),true,(29953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[5, 584, 48, 616, 32, 89, 608],⟨areaIndex (1,3,8),true,(215143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, false⟩,[6, 585, 49, 617, 46, 27],⟨areaIndex (1,7,8),true,(237413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 4, 28, 610, 613, 601, 52],⟨areaIndex (2,7,9),true,(100027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[18, 66, 608, 2, 614, 602, 53],⟨areaIndex (2,8,9),true,(15689/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(15689/125000)⟩, ⟨areaIndex (2,7,9),true,(100027/1000000)⟩, ⟨areaIndex (1,7,8),true,(237413/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(215143/500000)⟩, ⟨areaIndex (5,7,8),true,(29953/250000)⟩, ⟨areaIndex (3,7,9),true,(63207/500000)⟩,
   ⟨areaIndex (3,4,7),true,(199111/1000000)⟩, ⟨areaIndex (2,3,7),true,(14789/125000)⟩, ⟨areaIndex (1,4,7),false,(506049/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(411907/1000000)⟩, ⟨areaIndex (2,4,5),false,(259533/500000)⟩, ⟨areaIndex (2,3,5),false,(331441/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[8, 588, 2, 609, 36, 21, 625],⟨areaIndex (0,3,8),false,(123421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,4, true⟩,[9, 589, 3, 610, 47, 33],⟨areaIndex (0,4,8),true,(24887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[10, 590, 4, 611, 95, 8],⟨areaIndex (3,4,8),true,(164539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[11, 591, 5, 612, 47, 82],⟨areaIndex (4,5,8),true,(48919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[14, 0, 43, 604, 5, 591, 41],⟨areaIndex (7,8,9),true,(116233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[20, 1, 598, 2, 41, 51, 637],⟨areaIndex (0,1,8),true,(5021/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[21, 2, 599, 3, 41, 97, 84],⟨areaIndex (0,2,8),true,(304827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[22, 3, 600, 4, 25, 23],⟨areaIndex (3,8,9),false,(395723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[26, 595, 13, 14, 36, 608, 8],⟨areaIndex (2,7,8),true,(157277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,8, false⟩,[25, 46, 14, 54, 602, 33],⟨areaIndex (3,7,8),true,(109911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[26, 47, 15, 55, 25, 27],⟨areaIndex (4,5,7),false,(338637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[3, 6, 16, 1, 47, 5, 25],⟨areaIndex (0,1,7),true,(269109/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(269109/1000000)⟩, ⟨areaIndex (4,5,7),false,(338637/1000000)⟩, ⟨areaIndex (3,7,8),true,(109911/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(157277/1000000)⟩, ⟨areaIndex (3,8,9),false,(395723/1000000)⟩, ⟨areaIndex (0,2,8),true,(304827/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(5021/25000)⟩, ⟨areaIndex (7,8,9),true,(116233/1000000)⟩, ⟨areaIndex (4,5,8),true,(48919/500000)⟩,
   ⟨areaIndex (3,4,8),true,(164539/1000000)⟩, ⟨areaIndex (0,4,8),true,(24887/250000)⟩, ⟨areaIndex (0,3,8),false,(123421/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[4, 7, 17, 2, 47, 5, 639],⟨areaIndex (0,2,7),true,(4162/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[5, 8, 18, 3, 606, 29],⟨areaIndex (3,5,7),false,(90173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 18, 602, 10, 45, 26, 27],⟨areaIndex (1,2,8),true,(16391/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[4, 19, 603, 11, 21, 60],⟨areaIndex (3,7,8),true,(111567/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[0, 604],⟨areaIndex (1,3,4),true,(711417/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 642, 629],⟨areaIndex (0,1,3),true,(455109/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 643, 25],⟨areaIndex (0,2,3),true,(5971/12500)⟩⟩, .regular ⟨.polynomial 61,[89, 17, 16],⟨areaIndex (0,3,4),true,(239971/500000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 629, 620],⟨areaIndex (1,2,4),true,(25691/50000)⟩⟩, .regular ⟨.polynomial 36,[28, 68, 27],⟨areaIndex (2,3,4),true,(498361/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[29, 13, 6],⟨areaIndex (2,3,8),true,(96789/250000)⟩⟩, .regular ⟨.polynomial 39,[20, 616, 19],⟨areaIndex (3,4,5),true,(355377/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(355377/1000000)⟩, ⟨areaIndex (2,3,8),true,(96789/250000)⟩, ⟨areaIndex (2,3,4),true,(498361/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(25691/50000)⟩, ⟨areaIndex (0,3,4),true,(239971/500000)⟩, ⟨areaIndex (0,2,3),true,(5971/12500)⟩,
   ⟨areaIndex (0,1,3),true,(455109/1000000)⟩, ⟨areaIndex (1,3,4),true,(711417/1000000)⟩, ⟨areaIndex (3,7,8),true,(111567/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(16391/50000)⟩, ⟨areaIndex (3,5,7),false,(90173/500000)⟩, ⟨areaIndex (0,2,7),true,(4162/15625)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 40,[30, 29, 611],⟨areaIndex (3,4,9),true,(16741/40000)⟩⟩, .regular ⟨.polynomial 41,[9, 30, 20],⟨areaIndex (3,8,9),true,(177107/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 648, 658, 6, 46],⟨areaIndex (0,3,5),true,(286253/1000000)⟩⟩, .regular ⟨.polynomial 85,[6, 630, 642, 5, 93],⟨areaIndex (1,2,3),true,(154699/500000)⟩⟩,
   .regular ⟨.polynomial 117,[9, 640, 653, 0, 50],⟨areaIndex (2,3,7),true,(27109/200000)⟩⟩, .regular ⟨.polynomial 1,[9, 641, 654, 12, 51],⟨areaIndex (3,4,7),true,(12823/62500)⟩⟩,
   .regular ⟨.polynomial 118,[11, 6, 3, 8, 51],⟨areaIndex (2,3,5),true,(113913/200000)⟩⟩, .regular ⟨.polynomial 119,[4, 2, 656, 0, 17],⟨areaIndex (0,2,3),true,(508853/1000000)⟩⟩,
   .regular ⟨.polynomial 120,[0, 625, 5, 9, 43],⟨areaIndex (0,3,8),true,(14911/62500)⟩⟩, .regular ⟨.polynomial 120,[32, 44, 1, 626, 6],⟨areaIndex (2,3,8),false,(203149/500000)⟩⟩,
   .regular ⟨.polynomial 121,[2, 8, 1, 637, 0],⟨areaIndex (0,3,9),true,(498231/1000000)⟩⟩, .regular ⟨.polynomial 122,[8, 5, 660, 11, 21],⟨areaIndex (0,3,4),true,(50891/100000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(50891/100000)⟩, ⟨areaIndex (0,3,9),true,(498231/1000000)⟩, ⟨areaIndex (2,3,8),false,(203149/500000)⟩,
   ⟨areaIndex (0,3,8),true,(14911/62500)⟩, ⟨areaIndex (0,2,3),true,(508853/1000000)⟩, ⟨areaIndex (2,3,5),true,(113913/200000)⟩,
   ⟨areaIndex (3,4,7),true,(12823/62500)⟩, ⟨areaIndex (2,3,7),true,(27109/200000)⟩, ⟨areaIndex (1,2,3),true,(154699/500000)⟩,
   ⟨areaIndex (0,3,5),true,(286253/1000000)⟩, ⟨areaIndex (3,8,9),true,(177107/500000)⟩, ⟨areaIndex (3,4,9),true,(16741/40000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 123,[0, 629, 9, 33, 35],⟨areaIndex (3,4,5),true,(76509/200000)⟩⟩, .regular ⟨.polynomial 124,[10, 12, 2, 0, 53],⟨areaIndex (0,3,4),true,(285809/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(285809/500000)⟩, ⟨areaIndex (3,4,5),true,(76509/200000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 59)
    (index := areaIndex (0,3,4)) (low := (285809/500000))
    (high := (548513/1000000)) hb52
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmmmStage0
