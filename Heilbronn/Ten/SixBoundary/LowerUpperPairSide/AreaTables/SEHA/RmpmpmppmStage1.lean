module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((352771/1000000),(907/1000)), ((15361/100000),(397021/500000)), ((21133/200000),(115001/200000)), ((4883/20000),(217177/250000)), ((71/100),(1)), ((119863/1000000),(4499/8000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(326071644747/500000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (326071644747/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 1 2 3 5 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 3 5 2 4 7 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 7 9 2 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (0,1,3,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,3,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,3,4,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def terms10 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-1023/1000),[(1,3,4)]), ((-1023/1000),[(1,4,9)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,1,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,1,4) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,3,4) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,3,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,5,7) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (2,5,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (3,5,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 3 4 5 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 7 2 3 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 9 1 2 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 9 1 3 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation32 : Relation := .fan (2,3,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,8,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation35 : Relation := .six 1 3 0 4 7 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (3,5,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   clause10_holds S hbox hs,
   clause11_holds S hbox hs,
   clause12_holds S hbox hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 27, 16],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[42, 27, 39, 29, 7],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 37, 52, 38, 12],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩, .regular ⟨.polynomial 3,[31, 14, 24, 0, 2],⟨areaIndex (3,5,8),true,(95993/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 62, 26, 61, 31, 59, 6],⟨areaIndex (0,1,7),true,(100233/1000000)⟩⟩, .regular ⟨.polynomial 5,[17, 33, 25, 24, 28, 2, 5],⟨areaIndex (2,4,7),true,(4101/40000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 26, 31, 20, 34, 18, 9],⟨areaIndex (5,7,9),true,(28503/250000)⟩⟩, .regular ⟨.polynomial 7,[2, 57, 42],⟨areaIndex (0,1,3),true,(286233/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 52, 4],⟨areaIndex (0,3,5),true,(281993/1000000)⟩⟩, .regular ⟨.polynomial 9,[36, 3, 27],⟨areaIndex (2,3,4),true,(11541/40000)⟩⟩,
   .regular ⟨.polynomial 10,[62],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 11,[67],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,3,4),true,(11541/40000)⟩,
   ⟨areaIndex (0,3,5),true,(281993/1000000)⟩, ⟨areaIndex (0,1,3),true,(286233/1000000)⟩, ⟨areaIndex (5,7,9),true,(28503/250000)⟩,
   ⟨areaIndex (2,4,7),true,(4101/40000)⟩, ⟨areaIndex (0,1,7),true,(100233/1000000)⟩, ⟨areaIndex (3,5,8),true,(95993/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(110489/1000000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[31],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 13 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (1023/1000)⟩ [50, 14] ⟨areaIndex (1,4,9),true,(105663/1000000)⟩,
   .regular ⟨.polynomial 14,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,5),false,(28459/40000)⟩⟩,
   .regular ⟨.polynomial 15,[41],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[6, 52, 67, 12, 72, 22],⟨areaIndex (1,5,7),false,(45171/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[7, 53, 68, 13, 71, 59, 3],⟨areaIndex (2,5,7),false,(25961/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 54, 69, 14, 10, 55],⟨areaIndex (3,5,7),true,(12589/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[29, 52, 67, 74, 9, 8],⟨areaIndex (1,3,8),false,(618181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[26, 1, 52, 56, 59, 47, 19],⟨areaIndex (2,7,9),true,(9417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[1, 37, 51, 57, 55, 41, 35],⟨areaIndex (4,5,7),true,(60491/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[27, 36, 53, 55, 63, 17, 45],⟨areaIndex (2,7,8),true,(29937/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(29937/250000)⟩, ⟨areaIndex (4,5,7),true,(60491/500000)⟩, ⟨areaIndex (2,7,9),true,(9417/100000)⟩,
   ⟨areaIndex (1,3,8),false,(618181/1000000)⟩, ⟨areaIndex (3,5,7),true,(12589/100000)⟩, ⟨areaIndex (2,5,7),false,(25961/40000)⟩,
   ⟨areaIndex (1,5,7),false,(45171/62500)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(28459/40000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,4,9),true,(105663/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 35, 53, 54, 61, 43, 42],⟨areaIndex (3,4,8),true,(12331/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 43, 19, 52, 64, 59, 57],⟨areaIndex (1,7,8),true,(14931/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 6, 48, 53, 84, 18, 81],⟨areaIndex (0,1,7),true,(152439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 40, 48, 51, 85, 83, 82],⟨areaIndex (0,1,8),true,(1833/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 39, 4, 49, 56, 8],⟨areaIndex (3,5,8),true,(117483/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 79, 64],⟨areaIndex (0,1,3),true,(338439/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 77, 62],⟨areaIndex (0,1,4),true,(18957/62500)⟩⟩, .regular ⟨.polynomial 18,[80, 78, 6],⟨areaIndex (0,3,4),true,(30931/100000)⟩⟩,
   .regular ⟨.polynomial 19,[81, 76, 3],⟨areaIndex (0,3,5),true,(303483/1000000)⟩⟩, .regular ⟨.polynomial 20,[68, 7, 48],⟨areaIndex (1,3,8),true,(38181/125000)⟩⟩,
   .regular ⟨.polynomial 21,[64, 8, 45],⟨areaIndex (1,5,7),true,(38181/125000)⟩⟩, .regular ⟨.polynomial 22,[56, 11, 46],⟨areaIndex (2,5,7),true,(76437/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(76437/250000)⟩, ⟨areaIndex (1,5,7),true,(38181/125000)⟩, ⟨areaIndex (1,3,8),true,(38181/125000)⟩,
   ⟨areaIndex (0,3,5),true,(303483/1000000)⟩, ⟨areaIndex (0,3,4),true,(30931/100000)⟩, ⟨areaIndex (0,1,4),true,(18957/62500)⟩,
   ⟨areaIndex (0,1,3),true,(338439/1000000)⟩, ⟨areaIndex (3,5,8),true,(117483/1000000)⟩, ⟨areaIndex (0,1,8),true,(1833/15625)⟩,
   ⟨areaIndex (0,1,7),true,(152439/1000000)⟩, ⟨areaIndex (1,7,8),true,(14931/125000)⟩, ⟨areaIndex (3,4,8),true,(12331/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[16, 50, 29],⟨areaIndex (3,5,9),true,(166451/500000)⟩⟩, .regular ⟨.polynomial 24,[95, 73, 92, 79, 26],⟨areaIndex (1,2,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 64, 76, 66, 44],⟨areaIndex (2,5,9),true,(106603/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 74, 89, 75, 28],⟨areaIndex (3,5,7),true,(64331/500000)⟩⟩,
   .regular ⟨.polynomial 25,[82, 3, 76, 66, 25],⟨areaIndex (1,3,9),true,(52647/500000)⟩⟩, .regular ⟨.polynomial 26,[74, 58, 27, 60, 29],⟨areaIndex (4,5,9),true,(121591/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[70, 53, 63, 2, 23],⟨areaIndex (3,5,8),true,(2947/25000)⟩⟩, .regular ⟨.polynomial 27,[20, 2, 55, 79, 1, 78, 31],⟨areaIndex (5,7,9),true,(122869/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[72, 56, 5, 62, 70, 21, 31],⟨areaIndex (2,4,7),true,(27221/250000)⟩⟩, .regular ⟨.polynomial 29,[87, 1, 81, 23, 7, 59, 30],⟨areaIndex (1,7,9),true,(47531/500000)⟩⟩,
   .regular ⟨.polynomial 30,[65, 0, 79, 60, 82, 58, 34],⟨areaIndex (5,7,9),true,(68883/500000)⟩⟩, .regular ⟨.polynomial 8,[96, 91, 4],⟨areaIndex (0,3,5),true,(7597/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(7597/25000)⟩, ⟨areaIndex (5,7,9),true,(68883/500000)⟩, ⟨areaIndex (1,7,9),true,(47531/500000)⟩,
   ⟨areaIndex (2,4,7),true,(27221/250000)⟩, ⟨areaIndex (5,7,9),true,(122869/1000000)⟩, ⟨areaIndex (3,5,8),true,(2947/25000)⟩,
   ⟨areaIndex (4,5,9),true,(121591/1000000)⟩, ⟨areaIndex (1,3,9),true,(52647/500000)⟩, ⟨areaIndex (3,5,7),true,(64331/500000)⟩,
   ⟨areaIndex (2,5,9),true,(106603/1000000)⟩, ⟨areaIndex (1,2,5),true,(101513/1000000)⟩, ⟨areaIndex (3,5,9),true,(166451/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[75, 3, 66],⟨areaIndex (2,3,4),true,(73721/250000)⟩⟩, .regular ⟨.polynomial 10,[17],⟨areaIndex (0,1,3),false,(69069/100000)⟩⟩,
   .regular ⟨.polynomial 11,[19],⟨areaIndex (1,3,4),false,(43543/62500)⟩⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [96, 32] ⟨areaIndex (0,2,5),true,(101993/1000000)⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(176279/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[3, 88, 103, 26, 61, 60],⟨areaIndex (0,5,7),false,(713023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 89, 104, 27, 109, 59],⟨areaIndex (1,5,7),false,(711/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 90, 105, 28, 3, 17, 40],⟨areaIndex (2,5,7),false,(635347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 91, 106, 29, 8, 92],⟨areaIndex (3,5,7),true,(67181/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[66, 89, 104, 29, 7, 6],⟨areaIndex (1,3,8),false,(596481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 69, 101, 102, 116, 20, 98],⟨areaIndex (1,2,8),true,(9411/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[64, 2, 24, 94, 97, 85, 20],⟨areaIndex (2,7,9),true,(94277/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(94277/1000000)⟩, ⟨areaIndex (1,2,8),true,(9411/100000)⟩, ⟨areaIndex (1,3,8),false,(596481/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(67181/500000)⟩, ⟨areaIndex (2,5,7),false,(635347/1000000)⟩, ⟨areaIndex (1,5,7),false,(711/1000)⟩,
   ⟨areaIndex (0,5,7),false,(713023/1000000)⟩, ⟨areaIndex (2,4,5),false,(176279/250000)⟩, ⟨areaIndex (0,2,5),true,(101993/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(43543/62500)⟩, ⟨areaIndex (0,1,3),false,(69069/100000)⟩, ⟨areaIndex (2,3,4),true,(73721/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[2, 75, 34, 95, 93, 79, 73],⟨areaIndex (4,5,7),true,(61/500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[65, 74, 91, 93, 101, 16, 25],⟨areaIndex (2,7,8),true,(124277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 73, 36, 92, 99, 81, 80],⟨areaIndex (3,4,8),true,(12381/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[46, 81, 18, 90, 4, 29, 95],⟨areaIndex (1,7,8),true,(62613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[49, 7, 28, 91, 122, 34, 119],⟨areaIndex (0,1,7),true,(175737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 78, 86, 89, 123, 34, 120],⟨areaIndex (0,1,8),true,(60369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 77, 4, 87, 94, 9],⟨areaIndex (3,5,8),true,(30313/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[54, 20, 81, 10, 109, 29, 105],⟨areaIndex (1,2,7),true,(18801/200000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 118, 103],⟨areaIndex (0,1,3),true,(361737/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 116, 101],⟨areaIndex (0,1,4),true,(153369/500000)⟩⟩,
   .regular ⟨.polynomial 18,[119, 117, 7],⟨areaIndex (0,3,4),true,(30981/100000)⟩⟩, .regular ⟨.polynomial 19,[120, 115, 4],⟨areaIndex (0,3,5),true,(76813/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(76813/250000)⟩, ⟨areaIndex (0,3,4),true,(30981/100000)⟩, ⟨areaIndex (0,1,4),true,(153369/500000)⟩,
   ⟨areaIndex (0,1,3),true,(361737/1000000)⟩, ⟨areaIndex (1,2,7),true,(18801/200000)⟩, ⟨areaIndex (3,5,8),true,(30313/250000)⟩,
   ⟨areaIndex (0,1,8),true,(60369/500000)⟩, ⟨areaIndex (0,1,7),true,(175737/1000000)⟩, ⟨areaIndex (1,7,8),true,(62613/500000)⟩,
   ⟨areaIndex (3,4,8),true,(12381/100000)⟩, ⟨areaIndex (2,7,8),true,(124277/1000000)⟩, ⟨areaIndex (4,5,7),true,(61/500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[107, 8, 87],⟨areaIndex (1,3,8),true,(155613/500000)⟩⟩, .regular ⟨.polynomial 21,[103, 9, 84],⟨areaIndex (1,5,7),true,(155613/500000)⟩⟩,
   .regular ⟨.polynomial 22,[95, 12, 85],⟨areaIndex (2,5,7),true,(310277/1000000)⟩⟩, .regular ⟨.polynomial 24,[133, 111, 130, 117, 25],⟨areaIndex (1,2,5),true,(105967/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 102, 114, 104, 82],⟨areaIndex (2,5,9),true,(67/625)⟩⟩, .regular ⟨.polynomial 2,[5, 112, 127, 113, 27],⟨areaIndex (3,5,7),true,(4213/31250)⟩⟩,
   .regular ⟨.polynomial 3,[106, 89, 99, 0, 22],⟨areaIndex (3,5,8),true,(121319/1000000)⟩⟩, .regular ⟨.polynomial 28,[107, 91, 2, 97, 105, 18, 66],⟨areaIndex (2,4,7),true,(4363/40000)⟩⟩,
   .regular ⟨.polynomial 29,[122, 33, 116, 20, 4, 94, 65],⟨areaIndex (1,7,9),true,(12141/125000)⟩⟩, .regular ⟨.polynomial 30,[100, 0, 114, 95, 117, 93, 30],⟨areaIndex (5,7,9),true,(2857/20000)⟩⟩,
   .regular ⟨.polynomial 8,[131, 126, 3],⟨areaIndex (0,3,5),true,(307319/1000000)⟩⟩, .regular ⟨.polynomial 9,[110, 3, 101],⟨areaIndex (2,3,4),true,(11803/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(11803/40000)⟩, ⟨areaIndex (0,3,5),true,(307319/1000000)⟩, ⟨areaIndex (5,7,9),true,(2857/20000)⟩,
   ⟨areaIndex (1,7,9),true,(12141/125000)⟩, ⟨areaIndex (2,4,7),true,(4363/40000)⟩, ⟨areaIndex (3,5,8),true,(121319/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4213/31250)⟩, ⟨areaIndex (2,5,9),true,(67/625)⟩, ⟨areaIndex (1,2,5),true,(105967/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(310277/1000000)⟩, ⟨areaIndex (1,5,7),true,(155613/500000)⟩, ⟨areaIndex (1,3,8),true,(155613/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[13],⟨areaIndex (0,1,3),false,(69019/100000)⟩⟩, .regular ⟨.polynomial 10,[16],⟨areaIndex (0,3,4),false,(638263/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16],⟨areaIndex (1,3,4),false,(346631/500000)⟩⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [132, 31] ⟨areaIndex (0,2,5),true,(105723/1000000)⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,4,5),false,(28197/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 124, 139, 24, 97, 96],⟨areaIndex (0,5,7),false,(356451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 125, 140, 25, 145, 95],⟨areaIndex (1,5,7),false,(355399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 126, 141, 26, 3, 15, 76],⟨areaIndex (2,5,7),false,(9907/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 127, 142, 27, 9, 128],⟨areaIndex (3,5,7),true,(134923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 30, 140, 142, 8, 6],⟨areaIndex (1,3,8),false,(591653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 105, 137, 138, 152, 18, 26],⟨areaIndex (1,2,8),true,(47411/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[100, 2, 21, 130, 133, 121, 18],⟨areaIndex (2,7,9),true,(94333/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(94333/1000000)⟩, ⟨areaIndex (1,2,8),true,(47411/500000)⟩, ⟨areaIndex (1,3,8),false,(591653/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(134923/1000000)⟩, ⟨areaIndex (2,5,7),false,(9907/15625)⟩, ⟨areaIndex (1,5,7),false,(355399/500000)⟩,
   ⟨areaIndex (0,5,7),false,(356451/500000)⟩, ⟨areaIndex (2,4,5),false,(28197/40000)⟩, ⟨areaIndex (0,2,5),true,(105723/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(346631/500000)⟩, ⟨areaIndex (0,3,4),false,(638263/1000000)⟩, ⟨areaIndex (0,1,3),false,(69019/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[2, 111, 32, 131, 129, 115, 109],⟨areaIndex (4,5,7),true,(30559/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[101, 110, 127, 129, 29, 17, 22],⟨areaIndex (2,7,8),true,(125653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 109, 34, 128, 135, 117, 116],⟨areaIndex (3,4,8),true,(123819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[82, 117, 19, 126, 4, 26, 131],⟨areaIndex (1,7,8),true,(15781/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[85, 7, 25, 127, 158, 31, 155],⟨areaIndex (0,1,7),true,(46233/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 114, 122, 125, 159, 31, 156],⟨areaIndex (0,1,8),true,(60599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 113, 4, 123, 130, 9],⟨areaIndex (3,5,8),true,(121583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[90, 21, 117, 10, 145, 27, 141],⟨areaIndex (1,2,7),true,(23633/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 154, 139],⟨areaIndex (0,1,3),true,(92733/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 152, 137],⟨areaIndex (0,1,4),true,(153599/500000)⟩⟩,
   .regular ⟨.polynomial 18,[155, 153, 7],⟨areaIndex (0,3,4),true,(309819/1000000)⟩⟩, .regular ⟨.polynomial 19,[156, 151, 4],⟨areaIndex (0,3,5),true,(307583/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(307583/1000000)⟩, ⟨areaIndex (0,3,4),true,(309819/1000000)⟩, ⟨areaIndex (0,1,4),true,(153599/500000)⟩,
   ⟨areaIndex (0,1,3),true,(92733/250000)⟩, ⟨areaIndex (1,2,7),true,(23633/250000)⟩, ⟨areaIndex (3,5,8),true,(121583/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(60599/500000)⟩, ⟨areaIndex (0,1,7),true,(46233/250000)⟩, ⟨areaIndex (1,7,8),true,(15781/125000)⟩,
   ⟨areaIndex (3,4,8),true,(123819/1000000)⟩, ⟨areaIndex (2,7,8),true,(125653/1000000)⟩, ⟨areaIndex (4,5,7),true,(30559/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[143, 8, 123],⟨areaIndex (1,3,8),true,(39031/125000)⟩⟩, .regular ⟨.polynomial 21,[139, 9, 120],⟨areaIndex (1,5,7),true,(39031/125000)⟩⟩,
   .regular ⟨.polynomial 32,[137, 12, 125],⟨areaIndex (2,3,8),true,(311653/1000000)⟩⟩, .regular ⟨.polynomial 22,[132, 13, 122],⟨areaIndex (2,5,7),true,(311653/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[170, 148, 167, 154, 27],⟨areaIndex (1,2,5),true,(26511/250000)⟩⟩, .regular ⟨.polynomial 1,[0, 139, 151, 141, 119],⟨areaIndex (2,5,9),true,(10721/100000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 149, 164, 150, 29],⟨areaIndex (3,5,7),true,(67479/500000)⟩⟩, .regular ⟨.polynomial 3,[143, 126, 136, 0, 23],⟨areaIndex (3,5,8),true,(30397/250000)⟩⟩,
   .regular ⟨.polynomial 28,[144, 128, 2, 134, 142, 19, 103],⟨areaIndex (2,4,7),true,(6819/62500)⟩⟩, .regular ⟨.polynomial 29,[159, 35, 153, 21, 4, 131, 102],⟨areaIndex (1,7,9),true,(977/10000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 0, 151, 132, 154, 130, 31],⟨areaIndex (5,7,9),true,(8977/62500)⟩⟩, .regular ⟨.polynomial 8,[168, 163, 3],⟨areaIndex (0,3,5),true,(76897/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(76897/250000)⟩, ⟨areaIndex (5,7,9),true,(8977/62500)⟩, ⟨areaIndex (1,7,9),true,(977/10000)⟩,
   ⟨areaIndex (2,4,7),true,(6819/62500)⟩, ⟨areaIndex (3,5,8),true,(30397/250000)⟩, ⟨areaIndex (3,5,7),true,(67479/500000)⟩,
   ⟨areaIndex (2,5,9),true,(10721/100000)⟩, ⟨areaIndex (1,2,5),true,(26511/250000)⟩, ⟨areaIndex (2,5,7),true,(311653/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(311653/1000000)⟩, ⟨areaIndex (1,5,7),true,(39031/125000)⟩, ⟨areaIndex (1,3,8),true,(39031/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[13],⟨areaIndex (0,1,3),false,(690181/1000000)⟩⟩, .regular ⟨.polynomial 10,[16],⟨areaIndex (0,3,4),false,(157267/250000)⟩⟩,
   .regular ⟨.polynomial 11,[16],⟨areaIndex (1,3,4),false,(346401/500000)⟩⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [168, 31] ⟨areaIndex (0,2,5),true,(106077/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[3, 159, 174, 23, 132, 131],⟨areaIndex (0,5,7),false,(7129/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[4, 160, 175, 24, 1, 12, 110],⟨areaIndex (2,5,7),false,(316993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 161, 176, 25, 6, 162],⟨areaIndex (3,5,7),true,(134961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 28, 174, 176, 6, 4],⟨areaIndex (1,3,8),false,(73733/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 139, 171, 172, 186, 15, 24],⟨areaIndex (1,2,8),true,(94901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[134, 2, 19, 164, 167, 155, 15],⟨areaIndex (2,7,9),true,(47167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[2, 145, 30, 165, 163, 149, 143],⟨areaIndex (4,5,7),true,(4893/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[135, 144, 161, 163, 27, 14, 19],⟨areaIndex (2,7,8),true,(31557/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(31557/250000)⟩, ⟨areaIndex (4,5,7),true,(4893/40000)⟩, ⟨areaIndex (2,7,9),true,(47167/500000)⟩,
   ⟨areaIndex (1,2,8),true,(94901/1000000)⟩, ⟨areaIndex (1,3,8),false,(73733/125000)⟩, ⟨areaIndex (3,5,7),true,(134961/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(316993/500000)⟩, ⟨areaIndex (0,5,7),false,(7129/10000)⟩, ⟨areaIndex (0,2,5),true,(106077/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(346401/500000)⟩, ⟨areaIndex (0,3,4),false,(157267/250000)⟩, ⟨areaIndex (0,1,3),false,(690181/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[115, 150, 15, 159, 3, 23, 164],⟨areaIndex (1,7,8),true,(63211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[118, 6, 21, 160, 191, 28, 188],⟨areaIndex (0,1,7),true,(188499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[119, 18, 155, 23, 192, 29, 189],⟨areaIndex (0,1,8),true,(121497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 146, 3, 156, 163, 8],⟨areaIndex (3,5,8),true,(121601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[123, 17, 150, 9, 178, 23, 174],⟨areaIndex (1,2,7),true,(94541/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 187, 172],⟨areaIndex (0,1,3),true,(374499/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 185, 170],⟨areaIndex (0,1,4),true,(307497/1000000)⟩⟩, .regular ⟨.polynomial 19,[188, 183, 3],⟨areaIndex (0,3,5),true,(307601/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[175, 7, 155],⟨areaIndex (1,3,8),true,(156211/500000)⟩⟩, .regular ⟨.polynomial 32,[168, 9, 156],⟨areaIndex (2,3,8),true,(78057/250000)⟩⟩,
   .regular ⟨.polynomial 22,[163, 10, 153],⟨areaIndex (2,5,7),true,(78057/250000)⟩⟩, .regular ⟨.polynomial 24,[201, 179, 198, 185, 22],⟨areaIndex (1,2,5),true,(53023/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(53023/500000)⟩, ⟨areaIndex (2,5,7),true,(78057/250000)⟩, ⟨areaIndex (2,3,8),true,(78057/250000)⟩,
   ⟨areaIndex (1,3,8),true,(156211/500000)⟩, ⟨areaIndex (0,3,5),true,(307601/1000000)⟩, ⟨areaIndex (0,1,4),true,(307497/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(374499/1000000)⟩, ⟨areaIndex (1,2,7),true,(94541/1000000)⟩, ⟨areaIndex (3,5,8),true,(121601/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(121497/1000000)⟩, ⟨areaIndex (0,1,7),true,(188499/1000000)⟩, ⟨areaIndex (1,7,8),true,(63211/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 2,[4, 179, 194, 180, 23],⟨areaIndex (3,5,7),true,(67481/500000)⟩⟩, .regular ⟨.polynomial 28,[173, 157, 31, 163, 171, 14, 132],⟨areaIndex (2,4,7),true,(21823/200000)⟩⟩,
   .regular ⟨.polynomial 29,[188, 27, 182, 16, 2, 160, 131],⟨areaIndex (1,7,9),true,(97781/1000000)⟩⟩, .regular ⟨.polynomial 30,[166, 0, 180, 161, 183, 159, 24],⟨areaIndex (5,7,9),true,(71869/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10],⟨areaIndex (0,3,4),false,(625501/1000000)⟩⟩, .regular ⟨.polynomial 11,[10],⟨areaIndex (1,3,4),false,(692503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[1, 51, 197, 199, 29, 0],⟨areaIndex (1,3,8),false,(294541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[26, 162, 194, 195, 209, 7, 14],⟨areaIndex (1,2,8),true,(47451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[1, 167, 19, 187, 185, 171, 165],⟨areaIndex (4,5,7),true,(30591/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[157, 166, 183, 185, 16, 7, 10],⟨areaIndex (2,7,8),true,(63157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[137, 172, 8, 181, 2, 13, 186],⟨areaIndex (1,7,8),true,(31613/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[140, 10, 12, 182, 213, 17, 210],⟨areaIndex (0,1,7),true,(189903/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(189903/1000000)⟩, ⟨areaIndex (1,7,8),true,(31613/250000)⟩, ⟨areaIndex (2,7,8),true,(63157/500000)⟩,
   ⟨areaIndex (4,5,7),true,(30591/250000)⟩, ⟨areaIndex (1,2,8),true,(47451/500000)⟩, ⟨areaIndex (1,3,8),false,(294541/500000)⟩,
   ⟨areaIndex (1,3,4),false,(692503/1000000)⟩, ⟨areaIndex (0,3,4),false,(625501/1000000)⟩, ⟨areaIndex (5,7,9),true,(71869/500000)⟩,
   ⟨areaIndex (1,7,9),true,(97781/1000000)⟩, ⟨areaIndex (2,4,7),true,(21823/200000)⟩, ⟨areaIndex (3,5,7),true,(67481/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[141, 20, 177, 14, 214, 18, 211],⟨areaIndex (0,1,8),true,(121863/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 207, 192],⟨areaIndex (0,1,3),true,(375903/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 205, 190],⟨areaIndex (0,1,4),true,(307863/1000000)⟩⟩, .regular ⟨.polynomial 32,[186, 5, 174],⟨areaIndex (2,3,8),true,(156157/500000)⟩⟩,
   .regular ⟨.polynomial 22,[181, 6, 171],⟨areaIndex (2,5,7),true,(156157/500000)⟩⟩, .regular ⟨.polynomial 28,[189, 173, 47, 179, 187, 8, 148],⟨areaIndex (2,4,7),true,(109119/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[204, 14, 198, 32, 18, 176, 147],⟨areaIndex (1,7,9),true,(1528/15625)⟩⟩, .regular ⟨.polynomial 30,[182, 0, 196, 177, 199, 175, 13],⟨areaIndex (5,7,9),true,(71901/500000)⟩⟩,
   .regular ⟨.polynomial 10,[6],⟨areaIndex (0,3,4),false,(624097/1000000)⟩⟩, .regular ⟨.polynomial 11,[6],⟨areaIndex (1,3,4),false,(692137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[1, 67, 213, 215, 45, 0],⟨areaIndex (1,3,8),false,(58861/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[0, 182, 12, 202, 200, 186, 180],⟨areaIndex (4,5,7),true,(122387/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(122387/1000000)⟩, ⟨areaIndex (1,3,8),false,(58861/100000)⟩, ⟨areaIndex (1,3,4),false,(692137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(624097/1000000)⟩, ⟨areaIndex (5,7,9),true,(71901/500000)⟩, ⟨areaIndex (1,7,9),true,(1528/15625)⟩,
   ⟨areaIndex (2,4,7),true,(109119/1000000)⟩, ⟨areaIndex (2,5,7),true,(156157/500000)⟩, ⟨areaIndex (2,3,8),true,(156157/500000)⟩,
   ⟨areaIndex (0,1,4),true,(307863/1000000)⟩, ⟨areaIndex (0,1,3),true,(375903/1000000)⟩, ⟨areaIndex (0,1,8),true,(121863/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[172, 181, 198, 200, 31, 6, 7],⟨areaIndex (2,7,8),true,(126327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[154, 24, 8, 196, 227, 11, 224],⟨areaIndex (0,1,7),true,(95207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[155, 34, 191, 10, 228, 12, 225],⟨areaIndex (0,1,8),true,(122007/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 221, 206],⟨areaIndex (0,1,3),true,(188207/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 219, 204],⟨areaIndex (0,1,4),true,(308007/1000000)⟩⟩, .regular ⟨.polynomial 32,[200, 4, 188],⟨areaIndex (2,3,8),true,(312327/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[195, 5, 185],⟨areaIndex (2,5,7),true,(312327/1000000)⟩⟩, .regular ⟨.polynomial 28,[203, 187, 61, 193, 201, 7, 162],⟨areaIndex (2,4,7),true,(54561/500000)⟩⟩,
   .regular ⟨.polynomial 29,[218, 12, 212, 46, 32, 190, 161],⟨areaIndex (1,7,9),true,(48899/500000)⟩⟩, .regular ⟨.polynomial 30,[196, 0, 210, 191, 213, 189, 11],⟨areaIndex (5,7,9),true,(143879/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5],⟨areaIndex (1,3,4),false,(691993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[183, 192, 209, 211, 42, 3, 4],⟨areaIndex (2,7,8),true,(126329/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(126329/1000000)⟩, ⟨areaIndex (1,3,4),false,(691993/1000000)⟩, ⟨areaIndex (5,7,9),true,(143879/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(48899/500000)⟩, ⟨areaIndex (2,4,7),true,(54561/500000)⟩, ⟨areaIndex (2,5,7),true,(312327/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(312327/1000000)⟩, ⟨areaIndex (0,1,4),true,(308007/1000000)⟩, ⟨areaIndex (0,1,3),true,(188207/500000)⟩,
   ⟨areaIndex (0,1,8),true,(122007/1000000)⟩, ⟨areaIndex (0,1,7),true,(95207/500000)⟩, ⟨areaIndex (2,7,8),true,(126327/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[165, 35, 5, 207, 238, 8, 235],⟨areaIndex (0,1,7),true,(95297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[166, 45, 202, 7, 239, 9, 236],⟨areaIndex (0,1,8),true,(6103/50000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 232, 217],⟨areaIndex (0,1,3),true,(188297/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 230, 215],⟨areaIndex (0,1,4),true,(15403/50000)⟩⟩,
   .regular ⟨.polynomial 32,[211, 4, 199],⟨areaIndex (2,3,8),true,(312329/1000000)⟩⟩, .regular ⟨.polynomial 22,[206, 5, 196],⟨areaIndex (2,5,7),true,(312329/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[228, 8, 222, 56, 42, 200, 171],⟨areaIndex (1,7,9),true,(48903/500000)⟩⟩, .regular ⟨.polynomial 30,[206, 0, 220, 201, 223, 199, 8],⟨areaIndex (5,7,9),true,(14391/100000)⟩⟩,
   .regular ⟨.polynomial 10,[5],⟨areaIndex (0,3,4),false,(311703/500000)⟩⟩, .regular ⟨.polynomial 11,[5],⟨areaIndex (1,3,4),false,(34597/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[1, 91, 237, 239, 69, 0],⟨areaIndex (1,3,8),false,(588367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[195, 204, 221, 223, 4, 203, 3],⟨areaIndex (7,8,9),true,(50311/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(50311/500000)⟩, ⟨areaIndex (1,3,8),false,(588367/1000000)⟩, ⟨areaIndex (1,3,4),false,(34597/50000)⟩,
   ⟨areaIndex (0,3,4),false,(311703/500000)⟩, ⟨areaIndex (5,7,9),true,(14391/100000)⟩, ⟨areaIndex (1,7,9),true,(48903/500000)⟩,
   ⟨areaIndex (2,5,7),true,(312329/1000000)⟩, ⟨areaIndex (2,3,8),true,(312329/1000000)⟩, ⟨areaIndex (0,1,4),true,(15403/50000)⟩,
   ⟨areaIndex (0,1,3),true,(188297/500000)⟩, ⟨areaIndex (0,1,8),true,(6103/50000)⟩, ⟨areaIndex (0,1,7),true,(95297/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[177, 47, 6, 219, 250, 9, 247],⟨areaIndex (0,1,7),true,(2979/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[178, 57, 214, 8, 251, 10, 248],⟨areaIndex (0,1,8),true,(61039/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 244, 229],⟨areaIndex (0,1,3),true,(23541/62500)⟩⟩, .regular ⟨.polynomial 17,[1, 242, 227],⟨areaIndex (0,1,4),true,(154039/500000)⟩⟩,
   .regular ⟨.polynomial 33,[211, 210, 4],⟨areaIndex (3,8,9),true,(143311/500000)⟩⟩, .regular ⟨.polynomial 29,[239, 9, 233, 67, 53, 211, 182],⟨areaIndex (1,7,9),true,(9781/100000)⟩⟩,
   .regular ⟨.polynomial 30,[217, 0, 231, 212, 234, 210, 8],⟨areaIndex (5,7,9),true,(143921/1000000)⟩⟩, .regular ⟨.polynomial 11,[3],⟨areaIndex (1,3,4),false,(345961/500000)⟩⟩,
   .support 34 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [3, 9] ⟨areaIndex (1,3,9),true,(60887/500000)⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[186, 56, 15, 228, 259, 6, 256],⟨areaIndex (0,1,7),true,(95339/500000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 252, 237],⟨areaIndex (0,1,3),true,(188339/500000)⟩⟩, .regular ⟨.polynomial 35,[251, 2, 215, 0, 249, 238, 3],⟨areaIndex (0,7,9),true,(13723/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(13723/100000)⟩, ⟨areaIndex (0,1,3),true,(188339/500000)⟩, ⟨areaIndex (0,1,7),true,(95339/500000)⟩,
   ⟨areaIndex (1,3,9),true,(60887/500000)⟩, ⟨areaIndex (1,3,4),false,(345961/500000)⟩, ⟨areaIndex (5,7,9),true,(143921/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(9781/100000)⟩, ⟨areaIndex (3,8,9),true,(143311/500000)⟩, ⟨areaIndex (0,1,4),true,(154039/500000)⟩,
   ⟨areaIndex (0,1,3),true,(23541/62500)⟩, ⟨areaIndex (0,1,8),true,(61039/500000)⟩, ⟨areaIndex (0,1,7),true,(2979/15625)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[246, 5, 240, 74, 60, 218, 189],⟨areaIndex (1,7,9),true,(97811/1000000)⟩⟩, .regular ⟨.polynomial 30,[224, 0, 238, 219, 241, 217, 5],⟨areaIndex (5,7,9),true,(5757/40000)⟩⟩,
   .regular ⟨.polynomial 36,[61, 220, 0],⟨areaIndex (3,5,9),true,(371887/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(371887/1000000)⟩, ⟨areaIndex (5,7,9),true,(5757/40000)⟩, ⟨areaIndex (1,7,9),true,(97811/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(13723/100000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(121601/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(371887/1000000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmStage1
