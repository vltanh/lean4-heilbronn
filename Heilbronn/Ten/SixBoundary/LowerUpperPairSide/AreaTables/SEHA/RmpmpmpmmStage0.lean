module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(633479/1000000)), ((21139/200000),(544877/1000000)), ((88479/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((30399/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((207193/500000),(907/1000)), ((134959/1000000),(788563/1000000)), ((39739/200000),(645551/1000000)), ((16981/62500),(834349/1000000)), ((71/100),(1)), ((119863/1000000),(279409/500000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,4),false,(8629919/10000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(782514301917/1000000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (8629919/10000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (782514301917/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 0 2 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 4 3 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 9 0 1 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 7 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-1),[(1,2,4),(1,4,7)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,7)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,5,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,2,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,5,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (3,4,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 0 3 1 2 4 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 0 3 1 4 7 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 7 0 1 3 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,4,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 3 1 4 5 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,5,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 9 1 2 3 4

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (3,8,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 9 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (3,4,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (3,5,7,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 35, 17],⟨areaIndex (1,4,7),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 35, 31],⟨areaIndex (3,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 37, 17],⟨areaIndex (1,5,7),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 39, 57, 43, 10],⟨areaIndex (1,2,5),true,(93533/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 37, 42, 41, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[41, 35, 39, 37, 9],⟨areaIndex (1,5,8),true,(13143/125000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 30, 44, 33, 12],⟨areaIndex (2,5,9),true,(105533/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 42, 55, 44, 14],⟨areaIndex (3,4,7),true,(57819/500000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 43, 56, 44, 15],⟨areaIndex (3,5,7),true,(57819/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 25, 46, 33, 10],⟨areaIndex (1,3,9),true,(43/400)⟩⟩,
   .regular ⟨.polynomial 10,[44, 32, 40, 35, 8],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 11,[63, 46, 32, 67, 54, 6, 14],⟨areaIndex (0,2,7),true,(57929/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(57929/500000)⟩, ⟨areaIndex (1,2,8),true,(19871/200000)⟩, ⟨areaIndex (1,3,9),true,(43/400)⟩,
   ⟨areaIndex (3,5,7),true,(57819/500000)⟩, ⟨areaIndex (3,4,7),true,(57819/500000)⟩, ⟨areaIndex (2,5,9),true,(105533/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(13143/125000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,2,5),true,(93533/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(804171/1000000)⟩, ⟨areaIndex (3,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,4,7),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 42, 20, 49, 26, 44, 11],⟨areaIndex (3,5,8),true,(60091/500000)⟩⟩, .regular ⟨.polynomial 13,[69, 22, 48, 57, 61, 42, 13],⟨areaIndex (0,1,7),true,(56081/500000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 22, 44, 5, 48, 26, 11],⟨areaIndex (3,4,8),true,(125897/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 63, 50],⟨areaIndex (0,1,3),true,(149081/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 64, 42],⟨areaIndex (0,2,3),true,(150929/500000)⟩⟩, .regular ⟨.polynomial 17,[64, 62, 2],⟨areaIndex (0,3,4),true,(311897/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 60, 5],⟨areaIndex (0,3,5),true,(153091/500000)⟩⟩, .regular ⟨.polynomial 19,[8, 49, 41],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 55, 12],⟨areaIndex (1,4,7),false,(685667/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (0,1,3),false,(688103/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (0,3,4),false,(350919/500000)⟩⟩, .regular ⟨.polynomial 22,[60],⟨areaIndex (0,1,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(350919/500000)⟩, ⟨areaIndex (0,1,3),false,(688103/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(685667/1000000)⟩, ⟨areaIndex (1,2,4),true,(57071/200000)⟩, ⟨areaIndex (0,3,5),true,(153091/500000)⟩,
   ⟨areaIndex (0,3,4),true,(311897/1000000)⟩, ⟨areaIndex (0,2,3),true,(150929/500000)⟩, ⟨areaIndex (0,1,3),true,(149081/500000)⟩,
   ⟨areaIndex (3,4,8),true,(125897/1000000)⟩, ⟨areaIndex (0,1,7),true,(56081/500000)⟩, ⟨areaIndex (3,5,8),true,(60091/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 23 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [4, 3] ⟨areaIndex (1,2,7),true,(18819/200000)⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 26,[50],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 63, 76, 14, 4, 5],⟨areaIndex (0,4,7),false,(553483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 64, 77, 15, 84, 33],⟨areaIndex (1,4,7),false,(319141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[8, 65, 78, 16, 84, 33],⟨areaIndex (1,5,7),false,(14199/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[9, 66, 79, 17, 83, 5, 4],⟨areaIndex (2,5,7),false,(317793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[10, 67, 80, 18, 14, 69],⟨areaIndex (3,4,7),true,(135951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[11, 68, 81, 19, 14, 69],⟨areaIndex (3,5,7),true,(67589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[5, 44, 75, 79, 91, 14, 9],⟨areaIndex (1,2,8),true,(1961/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[38, 22, 29, 69, 73, 59, 28],⟨areaIndex (2,8,9),true,(96531/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(96531/1000000)⟩, ⟨areaIndex (1,2,8),true,(1961/15625)⟩, ⟨areaIndex (3,5,7),true,(67589/500000)⟩,
   ⟨areaIndex (3,4,7),true,(135951/1000000)⟩, ⟨areaIndex (2,5,7),false,(317793/500000)⟩, ⟨areaIndex (1,5,7),false,(14199/20000)⟩,
   ⟨areaIndex (1,4,7),false,(319141/500000)⟩, ⟨areaIndex (0,4,7),false,(553483/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (1,2,7),true,(18819/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 46, 64, 66, 90, 82, 79],⟨areaIndex (0,5,8),true,(1201/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 45, 65, 31, 74, 55, 4],⟨areaIndex (3,4,8),true,(178089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 4, 59, 64, 95, 22, 92],⟨areaIndex (0,1,7),true,(156109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 47, 58, 59, 66, 5],⟨areaIndex (3,5,8),true,(60663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[40, 49, 53, 7, 23, 93, 91],⟨areaIndex (0,2,7),true,(145913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[41, 50, 54, 8, 36, 21, 79],⟨areaIndex (1,2,7),true,(119873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[42, 51, 55, 9, 67, 64, 6],⟨areaIndex (2,7,8),true,(14827/125000)⟩⟩, .regular ⟨.polynomial 27,[4, 91, 78],⟨areaIndex (0,1,3),true,(342109/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 92, 70],⟨areaIndex (0,2,3),true,(331913/1000000)⟩⟩, .regular ⟨.polynomial 29,[92, 90, 7],⟨areaIndex (0,3,4),true,(364089/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[93, 9, 6],⟨areaIndex (0,3,5),true,(167213/500000)⟩⟩, .regular ⟨.polynomial 31,[10, 88, 55],⟨areaIndex (0,5,7),true,(3061/10000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(3061/10000)⟩, ⟨areaIndex (0,3,5),true,(167213/500000)⟩, ⟨areaIndex (0,3,4),true,(364089/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(331913/1000000)⟩, ⟨areaIndex (0,1,3),true,(342109/1000000)⟩, ⟨areaIndex (2,7,8),true,(14827/125000)⟩,
   ⟨areaIndex (1,2,7),true,(119873/1000000)⟩, ⟨areaIndex (0,2,7),true,(145913/1000000)⟩, ⟨areaIndex (3,5,8),true,(60663/500000)⟩,
   ⟨areaIndex (0,1,7),true,(156109/1000000)⟩, ⟨areaIndex (3,4,8),true,(178089/1000000)⟩, ⟨areaIndex (0,5,8),true,(1201/10000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[13, 78, 70],⟨areaIndex (1,2,4),true,(19469/62500)⟩⟩, .regular ⟨.polynomial 33,[75, 6, 63],⟨areaIndex (2,3,8),true,(38077/125000)⟩⟩,
   .regular ⟨.polynomial 34,[70, 7, 58],⟨areaIndex (2,5,7),true,(38077/125000)⟩⟩, .regular ⟨.polynomial 35,[18, 64, 60],⟨areaIndex (3,4,9),true,(321951/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[109, 84, 106, 3, 28],⟨areaIndex (1,2,5),true,(25359/200000)⟩⟩, .regular ⟨.polynomial 4,[4, 43, 91, 90, 55],⟨areaIndex (1,2,3),true,(54807/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 78, 92, 81, 60],⟨areaIndex (2,5,9),true,(109991/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 90, 103, 91, 33],⟨areaIndex (3,5,7),true,(34749/250000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 4, 93, 80, 28],⟨areaIndex (1,3,9),true,(138463/1000000)⟩⟩, .regular ⟨.polynomial 37,[112, 75, 103, 94, 34],⟨areaIndex (1,4,5),true,(52983/500000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 105, 80, 14, 88, 13, 35],⟨areaIndex (1,2,8),true,(130591/1000000)⟩⟩, .regular ⟨.polynomial 39,[90, 106, 69, 15, 89, 107, 36],⟨areaIndex (1,7,8),true,(47313/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(47313/500000)⟩, ⟨areaIndex (1,2,8),true,(130591/1000000)⟩, ⟨areaIndex (1,4,5),true,(52983/500000)⟩,
   ⟨areaIndex (1,3,9),true,(138463/1000000)⟩, ⟨areaIndex (3,5,7),true,(34749/250000)⟩, ⟨areaIndex (2,5,9),true,(109991/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(54807/500000)⟩, ⟨areaIndex (1,2,5),true,(25359/200000)⟩, ⟨areaIndex (3,4,9),true,(321951/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(38077/125000)⟩, ⟨areaIndex (2,3,8),true,(38077/125000)⟩, ⟨areaIndex (1,2,4),true,(19469/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[4, 90, 68, 97, 74, 2, 30],⟨areaIndex (3,5,8),true,(13681/100000)⟩⟩, .regular ⟨.polynomial 40,[17, 10, 14, 19, 115, 87, 64],⟨areaIndex (0,2,7),true,(154467/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 110, 88],⟨areaIndex (0,2,3),true,(340467/1000000)⟩⟩, .regular ⟨.polynomial 18,[110, 26, 2],⟨areaIndex (0,3,5),true,(34991/100000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 94, 86],⟨areaIndex (1,2,4),true,(316591/1000000)⟩⟩, .regular ⟨.polynomial 41,[100, 5, 79],⟨areaIndex (1,3,8),true,(140313/500000)⟩⟩,
   .regular ⟨.polynomial 42,[96, 6, 76],⟨areaIndex (1,4,7),true,(140313/500000)⟩⟩, .regular ⟨.polynomial 21,[21],⟨areaIndex (0,1,3),false,(635911/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[24],⟨areaIndex (0,3,4),false,(657891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[1, 104, 117, 30, 45, 0],⟨areaIndex (0,4,7),false,(255107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[2, 105, 118, 31, 125, 74],⟨areaIndex (1,4,7),false,(617269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[3, 106, 119, 32, 125, 74],⟨areaIndex (1,5,7),false,(686951/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(686951/1000000)⟩, ⟨areaIndex (1,4,7),false,(617269/1000000)⟩, ⟨areaIndex (0,4,7),false,(255107/500000)⟩,
   ⟨areaIndex (0,3,4),false,(657891/1000000)⟩, ⟨areaIndex (0,1,3),false,(635911/1000000)⟩, ⟨areaIndex (1,4,7),true,(140313/500000)⟩,
   ⟨areaIndex (1,3,8),true,(140313/500000)⟩, ⟨areaIndex (1,2,4),true,(316591/1000000)⟩, ⟨areaIndex (0,3,5),true,(34991/100000)⟩,
   ⟨areaIndex (0,2,3),true,(340467/1000000)⟩, ⟨areaIndex (0,2,7),true,(154467/1000000)⟩, ⟨areaIndex (3,5,8),true,(13681/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[4, 107, 120, 33, 26, 109],⟨areaIndex (3,4,7),true,(77371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 108, 121, 34, 9, 109],⟨areaIndex (3,5,7),true,(38167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 84, 115, 119, 131, 9, 32],⟨areaIndex (1,2,8),true,(138653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[79, 37, 105, 9, 111, 17],⟨areaIndex (1,5,8),true,(105421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[79, 15, 0, 10, 114, 100, 21],⟨areaIndex (2,8,9),true,(19563/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 87, 17, 107, 131, 123, 29],⟨areaIndex (0,5,8),true,(62553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 86, 18, 2, 115, 96, 5],⟨areaIndex (3,4,8),true,(91919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[52, 5, 28, 105, 136, 35, 133],⟨areaIndex (0,1,7),true,(176663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[80, 89, 93, 7, 26, 15, 118],⟨areaIndex (1,2,7),true,(31297/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[81, 90, 94, 8, 31, 103, 4],⟨areaIndex (2,7,8),true,(122431/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 130, 117],⟨areaIndex (0,1,3),true,(362663/1000000)⟩⟩, .regular ⟨.polynomial 29,[130, 128, 4],⟨areaIndex (0,3,4),true,(184919/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(184919/500000)⟩, ⟨areaIndex (0,1,3),true,(362663/1000000)⟩, ⟨areaIndex (2,7,8),true,(122431/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(31297/250000)⟩, ⟨areaIndex (0,1,7),true,(176663/1000000)⟩, ⟨areaIndex (3,4,8),true,(91919/500000)⟩,
   ⟨areaIndex (0,5,8),true,(62553/500000)⟩, ⟨areaIndex (2,8,9),true,(19563/200000)⟩, ⟨areaIndex (1,5,8),true,(105421/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(138653/1000000)⟩, ⟨areaIndex (3,5,7),true,(38167/250000)⟩, ⟨areaIndex (3,4,7),true,(77371/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[131, 6, 23],⟨areaIndex (0,3,5),true,(88729/250000)⟩⟩, .regular ⟨.polynomial 31,[7, 126, 93],⟨areaIndex (0,5,7),true,(155553/500000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 116, 108],⟨areaIndex (1,2,4),true,(324653/1000000)⟩⟩, .regular ⟨.polynomial 33,[113, 5, 101],⟨areaIndex (2,3,8),true,(308431/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[108, 6, 96],⟨areaIndex (2,5,7),true,(308431/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 102, 98],⟨areaIndex (3,4,9),true,(170371/500000)⟩⟩,
   .regular ⟨.polynomial 36,[147, 32, 144, 3, 66],⟨areaIndex (1,2,5),true,(65437/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 34, 129, 128, 93],⟨areaIndex (1,2,3),true,(24487/200000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 116, 130, 119, 98],⟨areaIndex (2,5,9),true,(110537/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 128, 141, 129, 25],⟨areaIndex (3,5,7),true,(767/5000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 4, 131, 118, 66],⟨areaIndex (1,3,9),true,(147379/1000000)⟩⟩, .regular ⟨.polynomial 37,[150, 113, 141, 132, 26],⟨areaIndex (1,4,5),true,(22609/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(22609/200000)⟩, ⟨areaIndex (1,3,9),true,(147379/1000000)⟩, ⟨areaIndex (3,5,7),true,(767/5000)⟩,
   ⟨areaIndex (2,5,9),true,(110537/1000000)⟩, ⟨areaIndex (1,2,3),true,(24487/200000)⟩, ⟨areaIndex (1,2,5),true,(65437/500000)⟩,
   ⟨areaIndex (3,4,9),true,(170371/500000)⟩, ⟨areaIndex (2,5,7),true,(308431/1000000)⟩, ⟨areaIndex (2,3,8),true,(308431/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(324653/1000000)⟩, ⟨areaIndex (0,5,7),true,(155553/500000)⟩, ⟨areaIndex (0,3,5),true,(88729/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[9, 143, 118, 13, 126, 33, 27],⟨areaIndex (1,2,8),true,(18161/125000)⟩⟩, .regular ⟨.polynomial 43,[1, 144, 108, 14, 127, 12, 28],⟨areaIndex (1,5,8),true,(117417/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 145, 108, 15, 128, 146, 29],⟨areaIndex (1,7,8),true,(52041/500000)⟩⟩, .regular ⟨.polynomial 12,[5, 129, 107, 136, 113, 3, 28],⟨areaIndex (3,5,8),true,(2261/15625)⟩⟩,
   .regular ⟨.polynomial 40,[17, 11, 15, 19, 154, 126, 103],⟨areaIndex (0,2,7),true,(83287/500000)⟩⟩, .regular ⟨.polynomial 16,[0, 149, 127],⟨areaIndex (0,2,3),true,(176287/500000)⟩⟩,
   .regular ⟨.polynomial 18,[149, 24, 2],⟨areaIndex (0,3,5),true,(36281/100000)⟩⟩, .regular ⟨.polynomial 19,[6, 133, 125],⟨areaIndex (1,2,4),true,(41411/125000)⟩⟩,
   .regular ⟨.polynomial 41,[139, 5, 118],⟨areaIndex (1,3,8),true,(145041/500000)⟩⟩, .regular ⟨.polynomial 42,[135, 6, 115],⟨areaIndex (1,4,7),true,(145041/500000)⟩⟩,
   .regular ⟨.polynomial 21,[22],⟨areaIndex (0,1,3),false,(315081/500000)⟩⟩, .regular ⟨.polynomial 21,[24],⟨areaIndex (0,3,4),false,(637337/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(637337/1000000)⟩, ⟨areaIndex (0,1,3),false,(315081/500000)⟩, ⟨areaIndex (1,4,7),true,(145041/500000)⟩,
   ⟨areaIndex (1,3,8),true,(145041/500000)⟩, ⟨areaIndex (1,2,4),true,(41411/125000)⟩, ⟨areaIndex (0,3,5),true,(36281/100000)⟩,
   ⟨areaIndex (0,2,3),true,(176287/500000)⟩, ⟨areaIndex (0,2,7),true,(83287/500000)⟩, ⟨areaIndex (3,5,8),true,(2261/15625)⟩,
   ⟨areaIndex (1,7,8),true,(52041/500000)⟩, ⟨areaIndex (1,5,8),true,(117417/1000000)⟩, ⟨areaIndex (1,2,8),true,(18161/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 23 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [4, 37] ⟨areaIndex (1,2,7),true,(131391/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[2, 144, 157, 29, 164, 113],⟨areaIndex (1,4,7),false,(307371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[3, 145, 158, 30, 164, 113],⟨areaIndex (1,5,7),false,(136837/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[4, 146, 159, 31, 27, 148],⟨areaIndex (3,4,7),true,(78501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 147, 160, 32, 9, 148],⟨areaIndex (3,5,7),true,(31193/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[116, 13, 15, 8, 151, 137, 20],⟨areaIndex (2,8,9),true,(98137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 124, 15, 144, 168, 160, 28],⟨areaIndex (0,5,8),true,(25199/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 123, 16, 17, 152, 133, 3],⟨areaIndex (3,4,8),true,(46419/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[89, 3, 27, 142, 173, 33, 170],⟨areaIndex (0,1,7),true,(1847/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[117, 126, 130, 5, 29, 139, 3],⟨areaIndex (2,7,8),true,(123031/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 166, 153],⟨areaIndex (0,1,3),true,(3707/10000)⟩⟩, .regular ⟨.polynomial 29,[166, 164, 3],⟨areaIndex (0,3,4),true,(92919/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(92919/250000)⟩, ⟨areaIndex (0,1,3),true,(3707/10000)⟩, ⟨areaIndex (2,7,8),true,(123031/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(1847/10000)⟩, ⟨areaIndex (3,4,8),true,(46419/250000)⟩, ⟨areaIndex (0,5,8),true,(25199/200000)⟩,
   ⟨areaIndex (2,8,9),true,(98137/1000000)⟩, ⟨areaIndex (3,5,7),true,(31193/200000)⟩, ⟨areaIndex (3,4,7),true,(78501/500000)⟩,
   ⟨areaIndex (1,5,7),false,(136837/200000)⟩, ⟨areaIndex (1,4,7),false,(307371/500000)⟩, ⟨areaIndex (1,2,7),true,(131391/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[167, 5, 20],⟨areaIndex (0,3,5),true,(363699/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 162, 129],⟨areaIndex (0,5,7),true,(62399/200000)⟩⟩,
   .regular ⟨.polynomial 33,[148, 4, 136],⟨areaIndex (2,3,8),true,(309031/1000000)⟩⟩, .regular ⟨.polynomial 34,[143, 5, 131],⟨areaIndex (2,5,7),true,(309031/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 137, 133],⟨areaIndex (3,4,9),true,(171501/500000)⟩⟩, .regular ⟨.polynomial 36,[182, 29, 179, 21, 101],⟨areaIndex (1,2,5),true,(67521/500000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 30, 180, 163, 129],⟨areaIndex (0,1,4),true,(6719/62500)⟩⟩, .regular ⟨.polynomial 4,[23, 32, 165, 164, 129],⟨areaIndex (1,2,3),true,(25353/200000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 152, 166, 155, 134],⟨areaIndex (2,5,9),true,(13887/125000)⟩⟩, .regular ⟨.polynomial 8,[8, 164, 177, 165, 22],⟨areaIndex (3,5,7),true,(2439/15625)⟩⟩,
   .regular ⟨.polynomial 9,[2, 5, 167, 154, 102],⟨areaIndex (1,3,9),true,(149823/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 149, 177, 168, 23],⟨areaIndex (1,4,5),true,(23391/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(23391/200000)⟩, ⟨areaIndex (1,3,9),true,(149823/1000000)⟩, ⟨areaIndex (3,5,7),true,(2439/15625)⟩,
   ⟨areaIndex (2,5,9),true,(13887/125000)⟩, ⟨areaIndex (1,2,3),true,(25353/200000)⟩, ⟨areaIndex (0,1,4),true,(6719/62500)⟩,
   ⟨areaIndex (1,2,5),true,(67521/500000)⟩, ⟨areaIndex (3,4,9),true,(171501/500000)⟩, ⟨areaIndex (2,5,7),true,(309031/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(309031/1000000)⟩, ⟨areaIndex (0,5,7),true,(62399/200000)⟩, ⟨areaIndex (0,3,5),true,(363699/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 38,[28, 179, 154, 13, 162, 30, 24],⟨areaIndex (1,2,8),true,(153881/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 180, 144, 14, 163, 12, 25],⟨areaIndex (1,5,8),true,(124229/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 181, 144, 15, 164, 182, 26],⟨areaIndex (1,7,8),true,(109991/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 165, 143, 172, 149, 3, 25],⟨areaIndex (3,5,8),true,(73149/500000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 12, 15, 27, 190, 162, 139],⟨areaIndex (0,2,7),true,(172691/1000000)⟩⟩, .regular ⟨.polynomial 16,[0, 185, 163],⟨areaIndex (0,2,3),true,(358691/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[185, 23, 2],⟨areaIndex (0,3,5),true,(365293/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 169, 161],⟨areaIndex (1,2,4),true,(339881/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[175, 5, 154],⟨areaIndex (1,3,8),true,(295991/1000000)⟩⟩, .regular ⟨.polynomial 42,[171, 6, 151],⟨areaIndex (1,4,7),true,(295991/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[22],⟨areaIndex (0,1,3),false,(157081/250000)⟩⟩, .regular ⟨.polynomial 21,[24],⟨areaIndex (0,3,4),false,(6293/10000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(6293/10000)⟩, ⟨areaIndex (0,1,3),false,(157081/250000)⟩, ⟨areaIndex (1,4,7),true,(295991/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(295991/1000000)⟩, ⟨areaIndex (1,2,4),true,(339881/1000000)⟩, ⟨areaIndex (0,3,5),true,(365293/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(358691/1000000)⟩, ⟨areaIndex (0,2,7),true,(172691/1000000)⟩, ⟨areaIndex (3,5,8),true,(73149/500000)⟩,
   ⟨areaIndex (1,7,8),true,(109991/1000000)⟩, ⟨areaIndex (1,5,8),true,(124229/1000000)⟩, ⟨areaIndex (1,2,8),true,(153881/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[17],⟨areaIndex (1,3,4),false,(55781/62500)⟩⟩, .support 23 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [5, 35] ⟨areaIndex (1,2,7),true,(135639/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 181, 194, 29, 19, 1],⟨areaIndex (1,4,7),false,(612383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 182, 195, 30, 201, 150],⟨areaIndex (1,5,7),false,(68329/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 183, 196, 31, 28, 185],⟨areaIndex (3,4,7),true,(157733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 184, 197, 32, 10, 185],⟨areaIndex (3,5,7),true,(39197/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[153, 14, 16, 9, 188, 174, 21],⟨areaIndex (2,8,9),true,(98409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 161, 16, 181, 205, 197, 29],⟨areaIndex (0,5,8),true,(126257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 160, 17, 18, 189, 170, 3],⟨areaIndex (3,4,8),true,(23321/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[126, 3, 29, 179, 210, 34, 207],⟨areaIndex (0,1,7),true,(187617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[154, 163, 167, 5, 31, 176, 3],⟨areaIndex (2,7,8),true,(61589/500000)⟩⟩, .regular ⟨.polynomial 27,[1, 203, 190],⟨areaIndex (0,1,3),true,(373617/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(373617/1000000)⟩, ⟨areaIndex (2,7,8),true,(61589/500000)⟩, ⟨areaIndex (0,1,7),true,(187617/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(23321/125000)⟩, ⟨areaIndex (0,5,8),true,(126257/1000000)⟩, ⟨areaIndex (2,8,9),true,(98409/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(39197/250000)⟩, ⟨areaIndex (3,4,7),true,(157733/1000000)⟩, ⟨areaIndex (1,5,7),false,(68329/100000)⟩,
   ⟨areaIndex (1,4,7),false,(612383/1000000)⟩, ⟨areaIndex (1,2,7),true,(135639/1000000)⟩, ⟨areaIndex (1,3,4),false,(55781/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[203, 201, 3],⟨areaIndex (0,3,4),true,(46571/125000)⟩⟩, .regular ⟨.polynomial 30,[204, 5, 21],⟨areaIndex (0,3,5),true,(73111/200000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 199, 166],⟨areaIndex (0,5,7),true,(312257/1000000)⟩⟩, .regular ⟨.polynomial 33,[185, 4, 173],⟨areaIndex (2,3,8),true,(154589/500000)⟩⟩,
   .regular ⟨.polynomial 34,[180, 5, 168],⟨areaIndex (2,5,7),true,(154589/500000)⟩⟩, .regular ⟨.polynomial 35,[12, 174, 170],⟨areaIndex (3,4,9),true,(343733/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[219, 30, 216, 22, 138],⟨areaIndex (1,2,5),true,(69421/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 31, 217, 200, 166],⟨areaIndex (0,1,4),true,(1708/15625)⟩⟩,
   .regular ⟨.polynomial 4,[24, 33, 202, 201, 166],⟨areaIndex (1,2,3),true,(12911/100000)⟩⟩, .regular ⟨.polynomial 6,[2, 189, 203, 192, 171],⟨areaIndex (2,5,9),true,(22321/200000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 201, 214, 202, 23],⟨areaIndex (3,5,7),true,(156827/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 5, 204, 191, 139],⟨areaIndex (1,3,9),true,(151069/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(151069/1000000)⟩, ⟨areaIndex (3,5,7),true,(156827/1000000)⟩, ⟨areaIndex (2,5,9),true,(22321/200000)⟩,
   ⟨areaIndex (1,2,3),true,(12911/100000)⟩, ⟨areaIndex (0,1,4),true,(1708/15625)⟩, ⟨areaIndex (1,2,5),true,(69421/500000)⟩,
   ⟨areaIndex (3,4,9),true,(343733/1000000)⟩, ⟨areaIndex (2,5,7),true,(154589/500000)⟩, ⟨areaIndex (2,3,8),true,(154589/500000)⟩,
   ⟨areaIndex (0,5,7),true,(312257/1000000)⟩, ⟨areaIndex (0,3,5),true,(73111/200000)⟩, ⟨areaIndex (0,3,4),true,(46571/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[4, 186, 214, 205, 24],⟨areaIndex (1,4,5),true,(29679/250000)⟩⟩, .regular ⟨.polynomial 38,[29, 216, 191, 13, 199, 31, 25],⟨areaIndex (1,2,8),true,(158451/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 217, 181, 14, 200, 12, 26],⟨areaIndex (1,5,8),true,(126781/1000000)⟩⟩, .regular ⟨.polynomial 39,[29, 218, 181, 15, 201, 219, 27],⟨areaIndex (1,7,8),true,(1127/10000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 202, 180, 209, 186, 3, 25],⟨areaIndex (3,5,8),true,(3681/25000)⟩⟩, .regular ⟨.polynomial 40,[17, 12, 15, 27, 227, 199, 176],⟨areaIndex (0,2,7),true,(175471/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 222, 200],⟨areaIndex (0,2,3),true,(361471/1000000)⟩⟩, .regular ⟨.polynomial 18,[222, 23, 2],⟨areaIndex (0,3,5),true,(366497/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 206, 198],⟨areaIndex (1,2,4),true,(344451/1000000)⟩⟩, .regular ⟨.polynomial 41,[212, 5, 191],⟨areaIndex (1,3,8),true,(2987/10000)⟩⟩,
   .regular ⟨.polynomial 42,[208, 6, 188],⟨areaIndex (1,4,7),true,(2987/10000)⟩⟩, .regular ⟨.polynomial 21,[22],⟨areaIndex (0,1,3),false,(78429/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(78429/125000)⟩, ⟨areaIndex (1,4,7),true,(2987/10000)⟩, ⟨areaIndex (1,3,8),true,(2987/10000)⟩,
   ⟨areaIndex (1,2,4),true,(344451/1000000)⟩, ⟨areaIndex (0,3,5),true,(366497/1000000)⟩, ⟨areaIndex (0,2,3),true,(361471/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(175471/1000000)⟩, ⟨areaIndex (3,5,8),true,(3681/25000)⟩, ⟨areaIndex (1,7,8),true,(1127/10000)⟩,
   ⟨areaIndex (1,5,8),true,(126781/1000000)⟩, ⟨areaIndex (1,2,8),true,(158451/1000000)⟩, ⟨areaIndex (1,4,5),true,(29679/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 21,[24],⟨areaIndex (0,3,4),false,(626383/1000000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (1,3,4),false,(13917/15625)⟩⟩,
   .support 23 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [5, 35] ⟨areaIndex (1,2,7),true,(138257/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 218, 231, 29, 19, 1],⟨areaIndex (1,4,7),false,(122089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 219, 232, 30, 238, 187],⟨areaIndex (1,5,7),false,(341427/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 220, 233, 31, 28, 222],⟨areaIndex (3,4,7),true,(15809/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 221, 234, 32, 10, 222],⟨areaIndex (3,5,7),true,(15719/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[190, 14, 16, 9, 225, 211, 21],⟨areaIndex (2,8,9),true,(24653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 198, 16, 218, 242, 234, 29],⟨areaIndex (0,5,8),true,(126403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 197, 17, 18, 226, 207, 3],⟨areaIndex (3,4,8),true,(23367/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[163, 3, 29, 216, 247, 34, 244],⟨areaIndex (0,1,7),true,(11791/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[191, 200, 204, 5, 31, 213, 3],⟨areaIndex (2,7,8),true,(123247/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(123247/1000000)⟩, ⟨areaIndex (0,1,7),true,(11791/62500)⟩, ⟨areaIndex (3,4,8),true,(23367/125000)⟩,
   ⟨areaIndex (0,5,8),true,(126403/1000000)⟩, ⟨areaIndex (2,8,9),true,(24653/250000)⟩, ⟨areaIndex (3,5,7),true,(15719/100000)⟩,
   ⟨areaIndex (3,4,7),true,(15809/100000)⟩, ⟨areaIndex (1,5,7),false,(341427/500000)⟩, ⟨areaIndex (1,4,7),false,(122089/200000)⟩,
   ⟨areaIndex (1,2,7),true,(138257/1000000)⟩, ⟨areaIndex (1,3,4),false,(13917/15625)⟩, ⟨areaIndex (0,3,4),false,(626383/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[1, 240, 227],⟨areaIndex (0,1,3),true,(5854/15625)⟩⟩, .regular ⟨.polynomial 29,[240, 238, 3],⟨areaIndex (0,3,4),true,(46617/125000)⟩⟩,
   .regular ⟨.polynomial 30,[241, 5, 21],⟨areaIndex (0,3,5),true,(366643/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 236, 203],⟨areaIndex (0,5,7),true,(312403/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[222, 4, 210],⟨areaIndex (2,3,8),true,(309247/1000000)⟩⟩, .regular ⟨.polynomial 34,[217, 5, 205],⟨areaIndex (2,5,7),true,(309247/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 211, 207],⟨areaIndex (3,4,9),true,(34409/100000)⟩⟩, .regular ⟨.polynomial 36,[256, 30, 253, 22, 175],⟨areaIndex (1,2,5),true,(70383/500000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 31, 254, 237, 203],⟨areaIndex (0,1,4),true,(110101/1000000)⟩⟩, .regular ⟨.polynomial 4,[24, 33, 239, 238, 203],⟨areaIndex (1,2,3),true,(26071/200000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 226, 240, 229, 208],⟨areaIndex (2,5,9),true,(111863/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 238, 251, 239, 23],⟨areaIndex (3,5,7),true,(157211/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(157211/1000000)⟩, ⟨areaIndex (2,5,9),true,(111863/1000000)⟩, ⟨areaIndex (1,2,3),true,(26071/200000)⟩,
   ⟨areaIndex (0,1,4),true,(110101/1000000)⟩, ⟨areaIndex (1,2,5),true,(70383/500000)⟩, ⟨areaIndex (3,4,9),true,(34409/100000)⟩,
   ⟨areaIndex (2,5,7),true,(309247/1000000)⟩, ⟨areaIndex (2,3,8),true,(309247/1000000)⟩, ⟨areaIndex (0,5,7),true,(312403/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(366643/1000000)⟩, ⟨areaIndex (0,3,4),true,(46617/125000)⟩, ⟨areaIndex (0,1,3),true,(5854/15625)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 9,[2, 5, 241, 228, 176],⟨areaIndex (1,3,9),true,(151727/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 223, 251, 242, 24],⟨areaIndex (1,4,5),true,(59693/500000)⟩⟩,
   .regular ⟨.polynomial 38,[29, 253, 228, 13, 236, 31, 25],⟨areaIndex (1,2,8),true,(80217/500000)⟩⟩, .regular ⟨.polynomial 43,[1, 254, 218, 14, 237, 12, 26],⟨areaIndex (1,5,8),true,(127787/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 255, 218, 15, 238, 256, 27],⟨areaIndex (1,7,8),true,(113781/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 239, 217, 246, 223, 3, 25],⟨areaIndex (3,5,8),true,(36967/250000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 12, 15, 27, 264, 236, 213],⟨areaIndex (0,2,7),true,(8847/50000)⟩⟩, .regular ⟨.polynomial 16,[0, 259, 237],⟨areaIndex (0,2,3),true,(18147/50000)⟩⟩,
   .regular ⟨.polynomial 18,[259, 23, 2],⟨areaIndex (0,3,5),true,(367271/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 243, 235],⟨areaIndex (1,2,4),true,(173217/500000)⟩⟩,
   .regular ⟨.polynomial 41,[249, 5, 228],⟨areaIndex (1,3,8),true,(299781/1000000)⟩⟩, .regular ⟨.polynomial 42,[245, 6, 225],⟨areaIndex (1,4,7),true,(299781/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(299781/1000000)⟩, ⟨areaIndex (1,3,8),true,(299781/1000000)⟩, ⟨areaIndex (1,2,4),true,(173217/500000)⟩,
   ⟨areaIndex (0,3,5),true,(367271/1000000)⟩, ⟨areaIndex (0,2,3),true,(18147/50000)⟩, ⟨areaIndex (0,2,7),true,(8847/50000)⟩,
   ⟨areaIndex (3,5,8),true,(36967/250000)⟩, ⟨areaIndex (1,7,8),true,(113781/1000000)⟩, ⟨areaIndex (1,5,8),true,(127787/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(80217/500000)⟩, ⟨areaIndex (1,4,5),true,(59693/500000)⟩, ⟨areaIndex (1,3,9),true,(151727/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[22],⟨areaIndex (0,1,3),false,(78383/125000)⟩⟩, .regular ⟨.polynomial 21,[24],⟨areaIndex (0,3,4),false,(9771/15625)⟩⟩,
   .regular ⟨.polynomial 22,[17],⟨areaIndex (1,3,4),false,(889899/1000000)⟩⟩, .support 23 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [5, 35] ⟨areaIndex (1,2,7),true,(139709/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 255, 268, 29, 19, 1],⟨areaIndex (1,4,7),false,(76201/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 256, 269, 30, 275, 224],⟨areaIndex (1,5,7),false,(682673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 257, 270, 31, 28, 259],⟨areaIndex (3,4,7),true,(158237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 258, 271, 32, 10, 259],⟨areaIndex (3,5,7),true,(157397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[227, 14, 16, 9, 262, 248, 21],⟨areaIndex (2,8,9),true,(9871/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 235, 16, 255, 279, 271, 29],⟨areaIndex (0,5,8),true,(126471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 234, 17, 18, 263, 244, 3],⟨areaIndex (3,4,8),true,(37417/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[200, 3, 29, 253, 284, 34, 281],⟨areaIndex (0,1,7),true,(23629/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(23629/125000)⟩, ⟨areaIndex (3,4,8),true,(37417/200000)⟩, ⟨areaIndex (0,5,8),true,(126471/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(9871/100000)⟩, ⟨areaIndex (3,5,7),true,(157397/1000000)⟩, ⟨areaIndex (3,4,7),true,(158237/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(682673/1000000)⟩, ⟨areaIndex (1,4,7),false,(76201/125000)⟩, ⟨areaIndex (1,2,7),true,(139709/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(889899/1000000)⟩, ⟨areaIndex (0,3,4),false,(9771/15625)⟩, ⟨areaIndex (0,1,3),false,(78383/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[228, 237, 241, 5, 31, 250, 3],⟨areaIndex (2,7,8),true,(1541/12500)⟩⟩, .regular ⟨.polynomial 27,[1, 277, 264],⟨areaIndex (0,1,3),true,(46879/125000)⟩⟩,
   .regular ⟨.polynomial 29,[277, 275, 3],⟨areaIndex (0,3,4),true,(74617/200000)⟩⟩, .regular ⟨.polynomial 30,[278, 5, 21],⟨areaIndex (0,3,5),true,(367339/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 273, 240],⟨areaIndex (0,5,7),true,(312471/1000000)⟩⟩, .regular ⟨.polynomial 33,[259, 4, 247],⟨areaIndex (2,3,8),true,(1933/6250)⟩⟩,
   .regular ⟨.polynomial 34,[254, 5, 242],⟨areaIndex (2,5,7),true,(1933/6250)⟩⟩, .regular ⟨.polynomial 35,[12, 248, 244],⟨areaIndex (3,4,9),true,(344237/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[293, 30, 290, 22, 212],⟨areaIndex (1,2,5),true,(35393/250000)⟩⟩, .regular ⟨.polynomial 44,[7, 31, 291, 274, 240],⟨areaIndex (0,1,4),true,(69/625)⟩⟩,
   .regular ⟨.polynomial 4,[24, 33, 276, 275, 240],⟨areaIndex (1,2,3),true,(26189/200000)⟩⟩, .regular ⟨.polynomial 6,[2, 263, 277, 266, 245],⟨areaIndex (2,5,9),true,(111971/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(111971/1000000)⟩, ⟨areaIndex (1,2,3),true,(26189/200000)⟩, ⟨areaIndex (0,1,4),true,(69/625)⟩,
   ⟨areaIndex (1,2,5),true,(35393/250000)⟩, ⟨areaIndex (3,4,9),true,(344237/1000000)⟩, ⟨areaIndex (2,5,7),true,(1933/6250)⟩,
   ⟨areaIndex (2,3,8),true,(1933/6250)⟩, ⟨areaIndex (0,5,7),true,(312471/1000000)⟩, ⟨areaIndex (0,3,5),true,(367339/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(74617/200000)⟩, ⟨areaIndex (0,1,3),true,(46879/125000)⟩, ⟨areaIndex (2,7,8),true,(1541/12500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 8,[8, 275, 288, 276, 23],⟨areaIndex (3,5,7),true,(157407/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 5, 278, 265, 213],⟨areaIndex (1,3,9),true,(38009/250000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 260, 288, 279, 24],⟨areaIndex (1,4,5),true,(29907/250000)⟩⟩, .regular ⟨.polynomial 38,[29, 290, 265, 13, 273, 31, 25],⟨areaIndex (1,2,8),true,(16127/100000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 291, 255, 14, 274, 12, 26],⟨areaIndex (1,5,8),true,(64097/500000)⟩⟩, .regular ⟨.polynomial 39,[29, 292, 255, 15, 275, 293, 27],⟨areaIndex (1,7,8),true,(114187/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 276, 254, 283, 260, 3, 25],⟨areaIndex (3,5,8),true,(74069/500000)⟩⟩, .regular ⟨.polynomial 40,[17, 12, 15, 27, 301, 273, 250],⟨areaIndex (0,2,7),true,(88853/500000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 296, 274],⟨areaIndex (0,2,3),true,(181853/500000)⟩⟩, .regular ⟨.polynomial 18,[296, 23, 2],⟨areaIndex (0,3,5),true,(367609/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 280, 272],⟨areaIndex (1,2,4),true,(34727/100000)⟩⟩, .regular ⟨.polynomial 41,[286, 5, 265],⟨areaIndex (1,3,8),true,(300187/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(300187/1000000)⟩, ⟨areaIndex (1,2,4),true,(34727/100000)⟩, ⟨areaIndex (0,3,5),true,(367609/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(181853/500000)⟩, ⟨areaIndex (0,2,7),true,(88853/500000)⟩, ⟨areaIndex (3,5,8),true,(74069/500000)⟩,
   ⟨areaIndex (1,7,8),true,(114187/1000000)⟩, ⟨areaIndex (1,5,8),true,(64097/500000)⟩, ⟨areaIndex (1,2,8),true,(16127/100000)⟩,
   ⟨areaIndex (1,4,5),true,(29907/250000)⟩, ⟨areaIndex (1,3,9),true,(38009/250000)⟩, ⟨areaIndex (3,5,7),true,(157407/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[282, 6, 262],⟨areaIndex (1,4,7),true,(300187/1000000)⟩⟩, .regular ⟨.polynomial 21,[22],⟨areaIndex (0,1,3),false,(125383/200000)⟩⟩,
   .regular ⟨.polynomial 21,[24],⟨areaIndex (0,3,4),false,(78121/125000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (1,3,4),false,(556/625)⟩⟩,
   .support 23 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [5, 35] ⟨areaIndex (1,2,7),true,(140331/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 292, 305, 29, 19, 1],⟨areaIndex (1,4,7),false,(609287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 293, 306, 30, 312, 261],⟨areaIndex (1,5,7),false,(3413/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 294, 307, 31, 28, 296],⟨areaIndex (3,4,7),true,(158297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 295, 308, 32, 10, 296],⟨areaIndex (3,5,7),true,(39371/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[264, 14, 16, 9, 299, 285, 21],⟨areaIndex (2,8,9),true,(98751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 272, 16, 292, 316, 308, 29],⟨areaIndex (0,5,8),true,(126499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 271, 17, 18, 300, 281, 3],⟨areaIndex (3,4,8),true,(37429/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(37429/200000)⟩, ⟨areaIndex (0,5,8),true,(126499/1000000)⟩, ⟨areaIndex (2,8,9),true,(98751/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(39371/250000)⟩, ⟨areaIndex (3,4,7),true,(158297/1000000)⟩, ⟨areaIndex (1,5,7),false,(3413/5000)⟩,
   ⟨areaIndex (1,4,7),false,(609287/1000000)⟩, ⟨areaIndex (1,2,7),true,(140331/1000000)⟩, ⟨areaIndex (1,3,4),false,(556/625)⟩,
   ⟨areaIndex (0,3,4),false,(78121/125000)⟩, ⟨areaIndex (0,1,3),false,(125383/200000)⟩, ⟨areaIndex (1,4,7),true,(300187/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[237, 3, 29, 290, 321, 34, 318],⟨areaIndex (0,1,7),true,(18917/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[265, 274, 278, 5, 31, 287, 3],⟨areaIndex (2,7,8),true,(61647/500000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 314, 301],⟨areaIndex (0,1,3),true,(37517/100000)⟩⟩, .regular ⟨.polynomial 29,[314, 312, 3],⟨areaIndex (0,3,4),true,(74629/200000)⟩⟩,
   .regular ⟨.polynomial 30,[315, 5, 21],⟨areaIndex (0,3,5),true,(367637/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 310, 277],⟨areaIndex (0,5,7),true,(312499/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[296, 4, 284],⟨areaIndex (2,3,8),true,(154647/500000)⟩⟩, .regular ⟨.polynomial 34,[291, 5, 279],⟨areaIndex (2,5,7),true,(154647/500000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 285, 281],⟨areaIndex (3,4,9),true,(344297/1000000)⟩⟩, .regular ⟨.polynomial 36,[330, 30, 327, 22, 249],⟨areaIndex (1,2,5),true,(1419/10000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 31, 328, 311, 277],⟨areaIndex (0,1,4),true,(110509/1000000)⟩⟩, .regular ⟨.polynomial 4,[24, 33, 313, 312, 277],⟨areaIndex (1,2,3),true,(131207/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(131207/1000000)⟩, ⟨areaIndex (0,1,4),true,(110509/1000000)⟩, ⟨areaIndex (1,2,5),true,(1419/10000)⟩,
   ⟨areaIndex (3,4,9),true,(344297/1000000)⟩, ⟨areaIndex (2,5,7),true,(154647/500000)⟩, ⟨areaIndex (2,3,8),true,(154647/500000)⟩,
   ⟨areaIndex (0,5,7),true,(312499/1000000)⟩, ⟨areaIndex (0,3,5),true,(367637/1000000)⟩, ⟨areaIndex (0,3,4),true,(74629/200000)⟩,
   ⟨areaIndex (0,1,3),true,(37517/100000)⟩, ⟨areaIndex (2,7,8),true,(61647/500000)⟩, ⟨areaIndex (0,1,7),true,(18917/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 6,[2, 300, 314, 303, 282],⟨areaIndex (2,5,9),true,(22403/200000)⟩⟩, .regular ⟨.polynomial 8,[8, 312, 325, 313, 23],⟨areaIndex (3,5,7),true,(157489/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 5, 315, 302, 250],⟨areaIndex (1,3,9),true,(38043/250000)⟩⟩, .regular ⟨.polynomial 37,[4, 297, 325, 316, 24],⟨areaIndex (1,4,5),true,(119717/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[29, 327, 302, 13, 310, 31, 25],⟨areaIndex (1,2,8),true,(80813/500000)⟩⟩, .regular ⟨.polynomial 43,[1, 328, 292, 14, 311, 12, 26],⟨areaIndex (1,5,8),true,(2567/20000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 329, 292, 15, 312, 330, 27],⟨areaIndex (1,7,8),true,(114337/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 313, 291, 320, 297, 3, 25],⟨areaIndex (3,5,8),true,(74121/500000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 12, 15, 27, 338, 310, 287],⟨areaIndex (0,2,7),true,(178027/1000000)⟩⟩, .regular ⟨.polynomial 16,[0, 333, 311],⟨areaIndex (0,2,3),true,(364027/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[333, 23, 2],⟨areaIndex (0,3,5),true,(367741/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 317, 309],⟨areaIndex (1,2,4),true,(173813/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(173813/500000)⟩, ⟨areaIndex (0,3,5),true,(367741/1000000)⟩, ⟨areaIndex (0,2,3),true,(364027/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(178027/1000000)⟩, ⟨areaIndex (3,5,8),true,(74121/500000)⟩, ⟨areaIndex (1,7,8),true,(114337/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(2567/20000)⟩, ⟨areaIndex (1,2,8),true,(80813/500000)⟩, ⟨areaIndex (1,4,5),true,(119717/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(38043/250000)⟩, ⟨areaIndex (3,5,7),true,(157489/1000000)⟩, ⟨areaIndex (2,5,9),true,(22403/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 41,[323, 5, 302],⟨areaIndex (1,3,8),true,(300337/1000000)⟩⟩, .regular ⟨.polynomial 42,[319, 6, 299],⟨areaIndex (1,4,7),true,(300337/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 7, 298],⟨areaIndex (1,5,7),true,(335687/1000000)⟩⟩, .regular ⟨.polynomial 21,[23],⟨areaIndex (0,1,3),false,(125371/200000)⟩⟩,
   .regular ⟨.polynomial 21,[25],⟨areaIndex (0,3,4),false,(62483/100000)⟩⟩, .regular ⟨.polynomial 22,[18],⟨areaIndex (1,3,4),false,(889491/1000000)⟩⟩,
   .support 23 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 36] ⟨areaIndex (1,2,7),true,(140583/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 330, 343, 30, 20, 1],⟨areaIndex (1,4,7),false,(609167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 331, 344, 31, 350, 299],⟨areaIndex (1,5,7),false,(682571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 332, 345, 32, 29, 334],⟨areaIndex (3,4,7),true,(158321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 333, 346, 33, 11, 334],⟨areaIndex (3,5,7),true,(157519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[302, 0, 8, 334, 337, 323, 22],⟨areaIndex (2,7,9),true,(18957/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(18957/200000)⟩, ⟨areaIndex (3,5,7),true,(157519/1000000)⟩, ⟨areaIndex (3,4,7),true,(158321/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(682571/1000000)⟩, ⟨areaIndex (1,4,7),false,(609167/1000000)⟩, ⟨areaIndex (1,2,7),true,(140583/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(889491/1000000)⟩, ⟨areaIndex (0,3,4),false,(62483/100000)⟩, ⟨areaIndex (0,1,3),false,(125371/200000)⟩,
   ⟨areaIndex (1,5,7),true,(335687/1000000)⟩, ⟨areaIndex (1,4,7),true,(300337/1000000)⟩, ⟨areaIndex (1,3,8),true,(300337/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[303, 16, 18, 11, 338, 324, 23],⟨areaIndex (2,8,9),true,(98767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 311, 18, 331, 355, 347, 31],⟨areaIndex (0,5,8),true,(12651/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 310, 19, 20, 339, 320, 4],⟨areaIndex (3,4,8),true,(5849/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[276, 4, 31, 329, 360, 36, 357],⟨areaIndex (0,1,7),true,(94611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[304, 313, 317, 6, 33, 326, 3],⟨areaIndex (2,7,8),true,(1233/10000)⟩⟩, .regular ⟨.polynomial 27,[1, 353, 340],⟨areaIndex (0,1,3),true,(187611/500000)⟩⟩,
   .regular ⟨.polynomial 29,[353, 351, 3],⟨areaIndex (0,3,4),true,(23323/62500)⟩⟩, .regular ⟨.polynomial 30,[354, 5, 23],⟨areaIndex (0,3,5),true,(45969/125000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 349, 316],⟨areaIndex (0,5,7),true,(31251/100000)⟩⟩, .regular ⟨.polynomial 34,[329, 4, 317],⟨areaIndex (2,5,7),true,(3093/10000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 323, 319],⟨areaIndex (3,4,9),true,(344321/1000000)⟩⟩, .regular ⟨.polynomial 36,[368, 31, 365, 23, 287],⟨areaIndex (1,2,5),true,(28407/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(28407/200000)⟩, ⟨areaIndex (3,4,9),true,(344321/1000000)⟩, ⟨areaIndex (2,5,7),true,(3093/10000)⟩,
   ⟨areaIndex (0,5,7),true,(31251/100000)⟩, ⟨areaIndex (0,3,5),true,(45969/125000)⟩, ⟨areaIndex (0,3,4),true,(23323/62500)⟩,
   ⟨areaIndex (0,1,3),true,(187611/500000)⟩, ⟨areaIndex (2,7,8),true,(1233/10000)⟩, ⟨areaIndex (0,1,7),true,(94611/500000)⟩,
   ⟨areaIndex (3,4,8),true,(5849/31250)⟩, ⟨areaIndex (0,5,8),true,(12651/100000)⟩, ⟨areaIndex (2,8,9),true,(98767/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[6, 32, 366, 349, 315],⟨areaIndex (0,1,4),true,(110549/1000000)⟩⟩, .regular ⟨.polynomial 4,[25, 34, 351, 350, 315],⟨areaIndex (1,2,3),true,(3283/25000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 338, 352, 341, 320],⟨areaIndex (2,5,9),true,(112033/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 350, 363, 351, 23],⟨areaIndex (3,5,7),true,(157521/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 5, 353, 340, 288],⟨areaIndex (1,3,9),true,(15223/100000)⟩⟩, .regular ⟨.polynomial 37,[4, 335, 363, 354, 24],⟨areaIndex (1,4,5),true,(119749/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 365, 340, 12, 348, 32, 25],⟨areaIndex (1,2,8),true,(161771/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 366, 330, 13, 349, 11, 26],⟨areaIndex (1,5,8),true,(16051/125000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 367, 330, 14, 350, 368, 27],⟨areaIndex (1,7,8),true,(14299/125000)⟩⟩, .regular ⟨.polynomial 12,[5, 351, 329, 358, 335, 3, 25],⟨areaIndex (3,5,8),true,(148281/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 12, 14, 27, 376, 348, 325],⟨areaIndex (0,2,7),true,(44539/250000)⟩⟩, .regular ⟨.polynomial 46,[9, 332, 360, 23, 35, 336, 295],⟨areaIndex (1,7,9),true,(153013/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(153013/1000000)⟩, ⟨areaIndex (0,2,7),true,(44539/250000)⟩, ⟨areaIndex (3,5,8),true,(148281/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(14299/125000)⟩, ⟨areaIndex (1,5,8),true,(16051/125000)⟩, ⟨areaIndex (1,2,8),true,(161771/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(119749/1000000)⟩, ⟨areaIndex (1,3,9),true,(15223/100000)⟩, ⟨areaIndex (3,5,7),true,(157521/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(112033/1000000)⟩, ⟨areaIndex (1,2,3),true,(3283/25000)⟩, ⟨areaIndex (0,1,4),true,(110549/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 16,[1, 372, 350],⟨areaIndex (0,2,3),true,(91039/250000)⟩⟩, .regular ⟨.polynomial 18,[372, 23, 3],⟨areaIndex (0,3,5),true,(367791/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 356, 348],⟨areaIndex (1,2,4),true,(347771/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 6, 335],⟨areaIndex (1,5,7),true,(1679/5000)⟩⟩,
   .regular ⟨.polynomial 21,[21],⟨areaIndex (0,1,3),false,(39177/62500)⟩⟩, .regular ⟨.polynomial 21,[23],⟨areaIndex (0,3,4),false,(312389/500000)⟩⟩,
   .regular ⟨.polynomial 22,[17],⟨areaIndex (1,3,4),false,(889451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[2, 366, 379, 27, 18, 0],⟨areaIndex (1,4,7),false,(609123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[3, 367, 380, 28, 386, 335],⟨areaIndex (1,5,7),false,(682559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[4, 368, 381, 29, 26, 370],⟨areaIndex (3,4,7),true,(15833/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 369, 382, 30, 8, 370],⟨areaIndex (3,5,7),true,(39383/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[340, 357, 365, 16, 11, 35, 344],⟨areaIndex (7,8,9),true,(100407/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(100407/1000000)⟩, ⟨areaIndex (3,5,7),true,(39383/250000)⟩, ⟨areaIndex (3,4,7),true,(15833/100000)⟩,
   ⟨areaIndex (1,5,7),false,(682559/1000000)⟩, ⟨areaIndex (1,4,7),false,(609123/1000000)⟩, ⟨areaIndex (1,3,4),false,(889451/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(312389/500000)⟩, ⟨areaIndex (0,1,3),false,(39177/62500)⟩, ⟨areaIndex (1,5,7),true,(1679/5000)⟩,
   ⟨areaIndex (1,2,4),true,(347771/1000000)⟩, ⟨areaIndex (0,3,5),true,(367791/1000000)⟩, ⟨areaIndex (0,2,3),true,(91039/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[339, 1, 8, 371, 374, 360, 21],⟨areaIndex (2,7,9),true,(94787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 347, 16, 367, 391, 383, 28],⟨areaIndex (0,5,8),true,(63257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 346, 17, 18, 375, 356, 4],⟨areaIndex (3,4,8),true,(187177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[312, 4, 29, 365, 396, 33, 393],⟨areaIndex (0,1,7),true,(189241/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 388, 375],⟨areaIndex (0,1,3),true,(375241/1000000)⟩⟩, .regular ⟨.polynomial 29,[388, 386, 2],⟨areaIndex (0,3,4),true,(373177/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[389, 4, 20],⟨areaIndex (0,3,5),true,(73559/200000)⟩⟩, .regular ⟨.polynomial 47,[357, 356, 7],⟨areaIndex (3,8,9),true,(286407/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 26, 398, 381, 347],⟨areaIndex (0,1,4),true,(110563/1000000)⟩⟩, .regular ⟨.polynomial 4,[18, 28, 383, 382, 347],⟨areaIndex (1,2,3),true,(16421/125000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 349, 5, 364, 383],⟨areaIndex (0,3,5),false,(841123/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 382, 395, 384, 18],⟨areaIndex (3,4,7),true,(158331/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(158331/1000000)⟩, ⟨areaIndex (0,3,5),false,(841123/1000000)⟩, ⟨areaIndex (1,2,3),true,(16421/125000)⟩,
   ⟨areaIndex (0,1,4),true,(110563/1000000)⟩, ⟨areaIndex (3,8,9),true,(286407/1000000)⟩, ⟨areaIndex (0,3,5),true,(73559/200000)⟩,
   ⟨areaIndex (0,3,4),true,(373177/1000000)⟩, ⟨areaIndex (0,1,3),true,(375241/1000000)⟩, ⟨areaIndex (0,1,7),true,(189241/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(187177/1000000)⟩, ⟨areaIndex (0,5,8),true,(63257/500000)⟩, ⟨areaIndex (2,7,9),true,(94787/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 8,[5, 383, 396, 384, 19],⟨areaIndex (3,5,7),true,(157533/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 367, 395, 386, 19],⟨areaIndex (1,4,5),true,(119761/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 397, 372, 9, 380, 25, 20],⟨areaIndex (1,2,8),true,(40457/250000)⟩⟩, .regular ⟨.polynomial 12,[2, 381, 359, 388, 365, 1, 19],⟨areaIndex (3,5,8),true,(29659/200000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 361, 389, 15, 25, 365, 324],⟨areaIndex (1,7,9),true,(1913/12500)⟩⟩, .regular ⟨.polynomial 49,[371, 16, 376, 366, 380, 362, 325],⟨areaIndex (5,7,9),true,(137731/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[401, 16, 2],⟨areaIndex (0,3,5),true,(367809/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 385, 377],⟨areaIndex (1,2,4),true,(86957/250000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 369, 365],⟨areaIndex (3,4,9),true,(344331/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 370, 3],⟨areaIndex (3,5,9),true,(48533/125000)⟩⟩,
   .support 23 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [2, 26] ⟨areaIndex (1,2,7),true,(140721/1000000)⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(140721/1000000)⟩, ⟨areaIndex (3,5,9),true,(48533/125000)⟩, ⟨areaIndex (3,4,9),true,(344331/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(86957/250000)⟩, ⟨areaIndex (0,3,5),true,(367809/1000000)⟩, ⟨areaIndex (5,7,9),true,(137731/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(1913/12500)⟩, ⟨areaIndex (3,5,8),true,(29659/200000)⟩, ⟨areaIndex (1,2,8),true,(40457/250000)⟩,
   ⟨areaIndex (1,4,5),true,(119761/1000000)⟩, ⟨areaIndex (3,5,7),true,(157533/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(367809/1000000)⟩, ⟨areaIndex (0,3,5),false,(841123/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(86957/250000)⟩, ⟨areaIndex (1,2,7),true,(140721/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(1913/12500)⟩, ⟨areaIndex (3,4,9),true,(344331/1000000)⟩, ⟨areaIndex (3,5,8),true,(29659/200000)⟩,
   ⟨areaIndex (3,5,9),true,(48533/125000)⟩, ⟨areaIndex (3,8,9),true,(286407/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmStage0
