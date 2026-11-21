module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(42763/62500)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((87131/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((176647/500000),(907/1000)), ((181679/1000000),(793281/1000000)), ((21133/200000),(574207/1000000)), ((4883/20000),(859841/1000000)), ((71/100),(1)), ((119863/1000000),(55369/100000))]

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(20849317/25000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(20356468227/31250000000)⟩, ⟨areaIndex (0,1,3),false,(101952927593/125000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (20849317/25000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (20356468227/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (101952927593/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 0 1 2 3 5 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 2 5 1 3 8 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 9 1 3 5 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 4 7 2 3 5 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 7 9 2 3 4 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .affine (0,1,3,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,5,8,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,8,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,1,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,4,7) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (0,5,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,5,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,5,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 7 2 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 8 2 3 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 9 0 1 3 4

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .fan (3,8,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 0 3 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 1 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 7 9 1 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 8 9 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,4,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .six 1 3 0 4 7 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (3,5,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[55, 40, 54, 41, 11],⟨areaIndex (3,5,7),true,(3467/31250)⟩⟩, .regular ⟨.polynomial 1,[47, 21, 42, 31, 4],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 14, 28, 22, 4],⟨areaIndex (3,5,8),true,(108503/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 65, 30, 64, 35, 62, 6],⟨areaIndex (0,1,7),true,(25069/250000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 29, 21, 49, 2, 30, 7],⟨areaIndex (1,8,9),true,(14567/125000)⟩⟩, .regular ⟨.polynomial 5,[2, 47, 40, 35, 44, 30, 11],⟨areaIndex (2,8,9),true,(97539/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 20, 31, 28, 36, 22, 6],⟨areaIndex (2,4,7),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 7,[30, 31, 36, 25, 40, 21, 11],⟨areaIndex (5,7,9),true,(28503/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 62, 48],⟨areaIndex (0,1,3),true,(71569/250000)⟩⟩, .regular ⟨.polynomial 9,[62, 58, 6],⟨areaIndex (0,3,5),true,(294503/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 5, 22],⟨areaIndex (1,5,9),true,(37817/125000)⟩⟩, .regular ⟨.polynomial 11,[43, 4, 33],⟨areaIndex (2,3,4),true,(12311/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(12311/40000)⟩, ⟨areaIndex (1,5,9),true,(37817/125000)⟩, ⟨areaIndex (0,3,5),true,(294503/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(71569/250000)⟩, ⟨areaIndex (5,7,9),true,(28503/250000)⟩, ⟨areaIndex (2,4,7),true,(4871/40000)⟩,
   ⟨areaIndex (2,8,9),true,(97539/1000000)⟩, ⟨areaIndex (1,8,9),true,(14567/125000)⟩, ⟨areaIndex (0,1,7),true,(25069/250000)⟩,
   ⟨areaIndex (3,5,8),true,(108503/1000000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (3,5,7),true,(3467/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 6, 24],⟨areaIndex (2,5,9),true,(283539/1000000)⟩⟩, .regular ⟨.polynomial 13,[69],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 14,[74],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[38],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,4,5),false,(27689/40000)⟩⟩,
   .regular ⟨.polynomial 17,[47],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 59, 73, 15, 76, 64, 2],⟨areaIndex (2,5,7),false,(25961/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 60, 74, 16, 10, 61],⟨areaIndex (3,5,7),true,(7969/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[7, 61, 75, 17, 73, 59, 44],⟨areaIndex (4,5,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[32, 59, 72, 80, 8, 7],⟨areaIndex (1,3,8),false,(123613/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[30, 35, 70, 72, 74, 1, 37],⟨areaIndex (4,7,8),true,(28797/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(28797/250000)⟩, ⟨areaIndex (1,3,8),false,(123613/200000)⟩, ⟨areaIndex (4,5,7),true,(116991/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(7969/62500)⟩, ⟨areaIndex (2,5,7),false,(25961/40000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(27689/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(283539/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[30, 3, 60, 64, 66, 54, 11],⟨areaIndex (2,7,9),true,(6931/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[31, 22, 60, 64, 67, 55, 12],⟨areaIndex (2,8,9),true,(2292/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[3, 45, 60, 66, 64, 49, 41],⟨areaIndex (4,5,7),true,(120987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[32, 42, 62, 64, 71, 20, 54],⟨areaIndex (2,7,8),true,(122381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 50, 21, 60, 71, 67, 65],⟨areaIndex (1,7,8),true,(62207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 8, 56, 61, 91, 20, 88],⟨areaIndex (0,1,7),true,(152453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 45, 56, 58, 92, 90, 89],⟨areaIndex (0,1,8),true,(29497/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 44, 3, 57, 64, 10],⟨areaIndex (3,5,8),true,(58857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[34, 44, 6, 58, 20, 55, 53],⟨areaIndex (3,4,8),true,(34423/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[34, 47, 51, 55, 74, 71, 22],⟨areaIndex (1,5,7),true,(168883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[35, 48, 52, 56, 67, 63, 21],⟨areaIndex (2,5,7),true,(16761/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[36, 49, 53, 57, 66, 63, 9],⟨areaIndex (2,7,8),true,(125119/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(125119/1000000)⟩, ⟨areaIndex (2,5,7),true,(16761/50000)⟩, ⟨areaIndex (1,5,7),true,(168883/500000)⟩,
   ⟨areaIndex (3,4,8),true,(34423/250000)⟩, ⟨areaIndex (3,5,8),true,(58857/500000)⟩, ⟨areaIndex (0,1,8),true,(29497/250000)⟩,
   ⟨areaIndex (0,1,7),true,(152453/1000000)⟩, ⟨areaIndex (1,7,8),true,(62207/500000)⟩, ⟨areaIndex (2,7,8),true,(122381/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(120987/1000000)⟩, ⟨areaIndex (2,8,9),true,(2292/15625)⟩, ⟨areaIndex (2,7,9),true,(6931/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[37, 50, 54, 58, 4, 51, 48],⟨areaIndex (5,7,8),true,(96311/1000000)⟩⟩, .regular ⟨.polynomial 18,[56, 0],⟨areaIndex (1,3,5),true,(696161/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[57, 1],⟨areaIndex (2,3,5),true,(696161/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 93, 79],⟨areaIndex (0,1,3),true,(338453/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 90, 77],⟨areaIndex (0,1,4),true,(75997/250000)⟩⟩, .regular ⟨.polynomial 22,[94, 91, 8],⟨areaIndex (0,3,4),true,(80923/250000)⟩⟩,
   .regular ⟨.polynomial 23,[95, 91, 10],⟨areaIndex (0,3,5),true,(151857/500000)⟩⟩, .regular ⟨.polynomial 24,[93, 91, 19],⟨areaIndex (0,4,7),true,(75297/250000)⟩⟩,
   .regular ⟨.polynomial 25,[93, 92, 7],⟨areaIndex (0,5,7),true,(282311/1000000)⟩⟩, .regular ⟨.polynomial 26,[85, 16, 64],⟨areaIndex (1,3,8),true,(155207/500000)⟩⟩,
   .regular ⟨.polynomial 27,[78, 10, 65],⟨areaIndex (2,3,8),true,(311119/1000000)⟩⟩, .regular ⟨.polynomial 28,[73, 21, 59],⟨areaIndex (2,5,9),true,(20793/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(20793/62500)⟩, ⟨areaIndex (2,3,8),true,(311119/1000000)⟩, ⟨areaIndex (1,3,8),true,(155207/500000)⟩,
   ⟨areaIndex (0,5,7),true,(282311/1000000)⟩, ⟨areaIndex (0,4,7),true,(75297/250000)⟩, ⟨areaIndex (0,3,5),true,(151857/500000)⟩,
   ⟨areaIndex (0,3,4),true,(80923/250000)⟩, ⟨areaIndex (0,1,4),true,(75997/250000)⟩, ⟨areaIndex (0,1,3),true,(338453/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(696161/1000000)⟩, ⟨areaIndex (1,3,5),true,(696161/1000000)⟩, ⟨areaIndex (5,7,8),true,(96311/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[27, 66, 40],⟨areaIndex (3,5,9),true,(83629/250000)⟩⟩, .regular ⟨.polynomial 30,[111, 11, 108, 95, 35],⟨areaIndex (1,2,5),true,(101791/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 90, 104, 12, 36],⟨areaIndex (3,5,7),true,(128971/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 14, 77, 0, 31],⟨areaIndex (3,5,8),true,(60893/500000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 96, 4, 92, 82, 18, 35],⟨areaIndex (1,7,9),true,(20609/200000)⟩⟩, .regular ⟨.polynomial 33,[4, 96, 5, 7, 83, 88, 36],⟨areaIndex (1,8,9),true,(31539/200000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 68, 6, 76, 84, 27, 38],⟨areaIndex (2,4,7),true,(33963/250000)⟩⟩, .regular ⟨.polynomial 34,[15, 69, 13, 2, 14, 73, 40],⟨areaIndex (0,7,9),true,(16141/125000)⟩⟩,
   .regular ⟨.polynomial 7,[79, 31, 85, 74, 17, 70, 37],⟨areaIndex (5,7,9),true,(140087/1000000)⟩⟩, .regular ⟨.polynomial 9,[110, 106, 5],⟨areaIndex (0,3,5),true,(153893/500000)⟩⟩,
   .regular ⟨.polynomial 35,[112, 2, 76],⟨areaIndex (0,3,9),true,(39391/125000)⟩⟩, .regular ⟨.polynomial 10,[94, 5, 71],⟨areaIndex (1,5,9),true,(68739/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(68739/200000)⟩, ⟨areaIndex (0,3,9),true,(39391/125000)⟩, ⟨areaIndex (0,3,5),true,(153893/500000)⟩,
   ⟨areaIndex (5,7,9),true,(140087/1000000)⟩, ⟨areaIndex (0,7,9),true,(16141/125000)⟩, ⟨areaIndex (2,4,7),true,(33963/250000)⟩,
   ⟨areaIndex (1,8,9),true,(31539/200000)⟩, ⟨areaIndex (1,7,9),true,(20609/200000)⟩, ⟨areaIndex (3,5,8),true,(60893/500000)⟩,
   ⟨areaIndex (3,5,7),true,(128971/1000000)⟩, ⟨areaIndex (1,2,5),true,(101791/1000000)⟩, ⟨areaIndex (3,5,9),true,(83629/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[92, 5, 82],⟨areaIndex (2,3,4),true,(80463/250000)⟩⟩, .regular ⟨.polynomial 13,[19],⟨areaIndex (0,1,3),false,(169077/250000)⟩⟩,
   .regular ⟨.polynomial 14,[21],⟨areaIndex (1,3,4),false,(174003/250000)⟩⟩, .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [18, 43] ⟨areaIndex (0,2,5),true,(103203/1000000)⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(169537/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[3, 105, 119, 35, 74, 73],⟨areaIndex (0,5,7),false,(70947/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[4, 106, 120, 36, 2, 16, 49],⟨areaIndex (2,5,7),false,(314683/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 107, 121, 37, 9, 29],⟨areaIndex (3,5,7),true,(69027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[78, 105, 118, 37, 6, 5],⟨areaIndex (1,3,8),false,(593831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 32, 117, 118, 131, 19, 113],⟨areaIndex (1,2,8),true,(11769/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[77, 82, 117, 119, 26, 43, 84],⟨areaIndex (4,7,8),true,(23591/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[77, 3, 37, 111, 113, 101, 23],⟨areaIndex (2,7,9),true,(14439/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(14439/125000)⟩, ⟨areaIndex (4,7,8),true,(23591/200000)⟩, ⟨areaIndex (1,2,8),true,(11769/125000)⟩,
   ⟨areaIndex (1,3,8),false,(593831/1000000)⟩, ⟨areaIndex (3,5,7),true,(69027/500000)⟩, ⟨areaIndex (2,5,7),false,(314683/500000)⟩,
   ⟨areaIndex (0,5,7),false,(70947/100000)⟩, ⟨areaIndex (2,4,5),false,(169537/250000)⟩, ⟨areaIndex (0,2,5),true,(103203/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(174003/250000)⟩, ⟨areaIndex (0,1,3),false,(169077/250000)⟩, ⟨areaIndex (2,3,4),true,(80463/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[78, 20, 107, 26, 114, 102, 24],⟨areaIndex (2,8,9),true,(168141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 92, 44, 113, 111, 96, 88],⟨areaIndex (4,5,7),true,(122129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[79, 89, 109, 111, 118, 19, 39],⟨areaIndex (2,7,8),true,(65999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[56, 97, 20, 107, 5, 29, 112],⟨areaIndex (1,7,8),true,(67057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[59, 8, 41, 108, 138, 36, 135],⟨areaIndex (0,1,7),true,(183717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 92, 103, 105, 139, 36, 136],⟨areaIndex (0,1,8),true,(60967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[13, 93, 104, 106, 6, 92, 21],⟨areaIndex (7,8,9),true,(6409/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 42, 4, 105, 40, 11],⟨areaIndex (3,5,8),true,(31733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[82, 92, 7, 106, 19, 103, 101],⟨areaIndex (3,4,8),true,(139261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[82, 95, 99, 103, 43, 119, 21],⟨areaIndex (1,5,7),true,(343571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[83, 96, 100, 104, 43, 111, 34],⟨areaIndex (2,5,7),true,(21381/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[84, 97, 101, 105, 36, 111, 10],⟨areaIndex (2,7,8),true,(66149/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(66149/500000)⟩, ⟨areaIndex (2,5,7),true,(21381/62500)⟩, ⟨areaIndex (1,5,7),true,(343571/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(139261/1000000)⟩, ⟨areaIndex (3,5,8),true,(31733/250000)⟩, ⟨areaIndex (7,8,9),true,(6409/62500)⟩,
   ⟨areaIndex (0,1,8),true,(60967/500000)⟩, ⟨areaIndex (0,1,7),true,(183717/1000000)⟩, ⟨areaIndex (1,7,8),true,(67057/500000)⟩,
   ⟨areaIndex (2,7,8),true,(65999/500000)⟩, ⟨areaIndex (4,5,7),true,(122129/1000000)⟩, ⟨areaIndex (2,8,9),true,(168141/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[85, 98, 102, 106, 4, 99, 96],⟨areaIndex (5,7,8),true,(97547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[69, 28, 103, 17, 131, 35, 127],⟨areaIndex (1,2,7),true,(47019/500000)⟩⟩,
   .regular ⟨.polynomial 18,[105, 1],⟨areaIndex (1,3,5),true,(697397/1000000)⟩⟩, .regular ⟨.polynomial 19,[106, 2],⟨areaIndex (2,3,5),true,(697397/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 142, 128],⟨areaIndex (0,1,3),true,(369717/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 139, 126],⟨areaIndex (0,1,4),true,(153967/500000)⟩⟩,
   .regular ⟨.polynomial 22,[143, 140, 9],⟨areaIndex (0,3,4),true,(325261/1000000)⟩⟩, .regular ⟨.polynomial 23,[144, 140, 11],⟨areaIndex (0,3,5),true,(78233/250000)⟩⟩,
   .regular ⟨.polynomial 24,[142, 140, 21],⟨areaIndex (0,4,7),true,(60791/200000)⟩⟩, .regular ⟨.polynomial 25,[142, 141, 8],⟨areaIndex (0,5,7),true,(283547/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[134, 18, 113],⟨areaIndex (1,3,8),true,(160057/500000)⟩⟩, .regular ⟨.polynomial 27,[127, 11, 114],⟨areaIndex (2,3,8),true,(159149/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(159149/500000)⟩, ⟨areaIndex (1,3,8),true,(160057/500000)⟩, ⟨areaIndex (0,5,7),true,(283547/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(60791/200000)⟩, ⟨areaIndex (0,3,5),true,(78233/250000)⟩, ⟨areaIndex (0,3,4),true,(325261/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(153967/500000)⟩, ⟨areaIndex (0,1,3),true,(369717/1000000)⟩, ⟨areaIndex (2,3,5),true,(697397/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(697397/1000000)⟩, ⟨areaIndex (1,2,7),true,(47019/500000)⟩, ⟨areaIndex (5,7,8),true,(97547/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[122, 23, 108],⟨areaIndex (2,5,9),true,(354141/1000000)⟩⟩, .regular ⟨.polynomial 29,[29, 115, 40],⟨areaIndex (3,5,9),true,(371141/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[117, 116, 19],⟨areaIndex (3,8,9),true,(9017/31250)⟩⟩, .regular ⟨.polynomial 30,[161, 12, 158, 145, 37],⟨areaIndex (1,2,5),true,(6793/62500)⟩⟩,
   .regular ⟨.polynomial 0,[8, 140, 154, 13, 38],⟨areaIndex (3,5,7),true,(138931/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 16, 127, 0, 34],⟨areaIndex (3,5,8),true,(6431/50000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 16, 5, 142, 132, 20, 85],⟨areaIndex (1,7,9),true,(5501/50000)⟩⟩, .regular ⟨.polynomial 33,[5, 33, 6, 8, 133, 138, 86],⟨areaIndex (1,8,9),true,(173051/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[157, 7, 5, 40, 45, 130, 87],⟨areaIndex (0,8,9),true,(6341/62500)⟩⟩, .regular ⟨.polynomial 6,[17, 119, 8, 127, 135, 31, 89],⟨areaIndex (2,4,7),true,(34667/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 120, 15, 3, 16, 124, 43],⟨areaIndex (0,7,9),true,(141961/1000000)⟩⟩, .regular ⟨.polynomial 39,[153, 50, 20, 35, 7, 125, 90],⟨areaIndex (1,7,9),true,(57163/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(57163/500000)⟩, ⟨areaIndex (0,7,9),true,(141961/1000000)⟩, ⟨areaIndex (2,4,7),true,(34667/250000)⟩,
   ⟨areaIndex (0,8,9),true,(6341/62500)⟩, ⟨areaIndex (1,8,9),true,(173051/1000000)⟩, ⟨areaIndex (1,7,9),true,(5501/50000)⟩,
   ⟨areaIndex (3,5,8),true,(6431/50000)⟩, ⟨areaIndex (3,5,7),true,(138931/1000000)⟩, ⟨areaIndex (1,2,5),true,(6793/62500)⟩,
   ⟨areaIndex (3,8,9),true,(9017/31250)⟩, ⟨areaIndex (3,5,9),true,(371141/1000000)⟩, ⟨areaIndex (2,5,9),true,(354141/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[131, 0, 146, 126, 21, 122, 45],⟨areaIndex (5,7,9),true,(7287/50000)⟩⟩, .regular ⟨.polynomial 41,[48, 121, 132, 36, 138, 10, 92],⟨areaIndex (4,8,9),true,(139/1000)⟩⟩,
   .regular ⟨.polynomial 9,[163, 159, 8],⟨areaIndex (0,3,5),true,(15731/50000)⟩⟩, .regular ⟨.polynomial 35,[165, 4, 129],⟨areaIndex (0,3,9),true,(327961/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[162, 7, 2],⟨areaIndex (0,4,9),true,(20841/62500)⟩⟩, .regular ⟨.polynomial 10,[148, 9, 125],⟨areaIndex (1,5,9),true,(359051/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[146, 8, 136],⟨areaIndex (2,3,4),true,(81167/250000)⟩⟩, .regular ⟨.polynomial 13,[24],⟨areaIndex (0,1,3),false,(674739/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[27],⟨areaIndex (0,3,4),false,(630283/1000000)⟩⟩, .regular ⟨.polynomial 14,[27],⟨areaIndex (1,3,4),false,(346033/500000)⟩⟩,
   .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [24, 51] ⟨areaIndex (0,2,5),true,(6819/62500)⟩, .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [20, 50] ⟨areaIndex (1,3,9),true,(121049/1000000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(121049/1000000)⟩, ⟨areaIndex (0,2,5),true,(6819/62500)⟩, ⟨areaIndex (1,3,4),false,(346033/500000)⟩,
   ⟨areaIndex (0,3,4),false,(630283/1000000)⟩, ⟨areaIndex (0,1,3),false,(674739/1000000)⟩, ⟨areaIndex (2,3,4),true,(81167/250000)⟩,
   ⟨areaIndex (1,5,9),true,(359051/1000000)⟩, ⟨areaIndex (0,4,9),true,(20841/62500)⟩, ⟨areaIndex (0,3,9),true,(327961/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(15731/50000)⟩, ⟨areaIndex (4,8,9),true,(139/1000)⟩, ⟨areaIndex (5,7,9),true,(7287/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[5],⟨areaIndex (2,4,5),false,(168833/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[5, 161, 175, 44, 130, 129],⟨areaIndex (0,5,7),false,(709073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 162, 176, 45, 3, 22, 105],⟨areaIndex (2,5,7),false,(156739/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 163, 177, 46, 12, 36],⟨areaIndex (3,5,7),true,(139487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 43, 174, 177, 8, 6],⟨areaIndex (1,3,8),false,(293061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 40, 173, 174, 187, 25, 39],⟨areaIndex (1,2,8),true,(95193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[133, 138, 21, 175, 33, 52, 140],⟨areaIndex (4,7,8),true,(14831/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[133, 3, 45, 167, 169, 157, 30],⟨areaIndex (2,7,9),true,(117527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[134, 26, 163, 33, 170, 158, 31],⟨areaIndex (2,8,9),true,(11089/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 148, 53, 169, 167, 152, 144],⟨areaIndex (4,5,7),true,(7657/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[135, 145, 165, 167, 44, 24, 47],⟨areaIndex (2,7,8),true,(67039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[112, 153, 25, 163, 5, 36, 168],⟨areaIndex (1,7,8),true,(136963/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(136963/1000000)⟩, ⟨areaIndex (2,7,8),true,(67039/500000)⟩, ⟨areaIndex (4,5,7),true,(7657/62500)⟩,
   ⟨areaIndex (2,8,9),true,(11089/62500)⟩, ⟨areaIndex (2,7,9),true,(117527/1000000)⟩, ⟨areaIndex (4,7,8),true,(14831/125000)⟩,
   ⟨areaIndex (1,2,8),true,(95193/1000000)⟩, ⟨areaIndex (1,3,8),false,(293061/500000)⟩, ⟨areaIndex (3,5,7),true,(139487/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(156739/250000)⟩, ⟨areaIndex (0,5,7),false,(709073/1000000)⟩, ⟨areaIndex (2,4,5),false,(168833/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[115, 8, 49, 164, 194, 43, 191],⟨areaIndex (0,1,7),true,(19737/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 148, 159, 161, 195, 43, 192],⟨areaIndex (0,1,8),true,(61299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[13, 149, 160, 162, 6, 148, 25],⟨areaIndex (7,8,9),true,(2591/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 50, 4, 161, 47, 11],⟨areaIndex (3,5,8),true,(129197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[138, 148, 7, 162, 21, 159, 157],⟨areaIndex (3,4,8),true,(17447/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[138, 151, 155, 159, 50, 175, 23],⟨areaIndex (1,5,7),true,(172897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[139, 152, 156, 160, 50, 167, 41],⟨areaIndex (2,5,7),true,(21571/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[140, 153, 157, 161, 43, 167, 10],⟨areaIndex (2,7,8),true,(16813/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[141, 154, 158, 162, 4, 155, 152],⟨areaIndex (5,7,8),true,(1957/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[125, 32, 159, 17, 187, 41, 183],⟨areaIndex (1,2,7),true,(94853/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[161, 1],⟨areaIndex (1,3,5),true,(6977/10000)⟩⟩, .regular ⟨.polynomial 19,[162, 2],⟨areaIndex (2,3,5),true,(6977/10000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(6977/10000)⟩, ⟨areaIndex (1,3,5),true,(6977/10000)⟩, ⟨areaIndex (1,2,7),true,(94853/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(1957/20000)⟩, ⟨areaIndex (2,7,8),true,(16813/125000)⟩, ⟨areaIndex (2,5,7),true,(21571/62500)⟩,
   ⟨areaIndex (1,5,7),true,(172897/500000)⟩, ⟨areaIndex (3,4,8),true,(17447/125000)⟩, ⟨areaIndex (3,5,8),true,(129197/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(2591/25000)⟩, ⟨areaIndex (0,1,8),true,(61299/500000)⟩, ⟨areaIndex (0,1,7),true,(19737/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[11, 198, 184],⟨areaIndex (0,1,3),true,(38337/100000)⟩⟩, .regular ⟨.polynomial 21,[11, 195, 182],⟨areaIndex (0,1,4),true,(154299/500000)⟩⟩,
   .regular ⟨.polynomial 22,[199, 196, 9],⟨areaIndex (0,3,4),true,(40697/125000)⟩⟩, .regular ⟨.polynomial 23,[200, 196, 11],⟨areaIndex (0,3,5),true,(315197/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[198, 196, 21],⟨areaIndex (0,4,7),true,(38081/125000)⟩⟩, .regular ⟨.polynomial 25,[198, 197, 8],⟨areaIndex (0,5,7),true,(5677/20000)⟩⟩,
   .regular ⟨.polynomial 26,[190, 18, 169],⟨areaIndex (1,3,8),true,(322963/1000000)⟩⟩, .regular ⟨.polynomial 27,[183, 11, 170],⟨areaIndex (2,3,8),true,(40063/125000)⟩⟩,
   .regular ⟨.polynomial 28,[178, 23, 164],⟨areaIndex (2,5,9),true,(11357/31250)⟩⟩, .regular ⟨.polynomial 29,[29, 171, 44],⟨areaIndex (3,5,9),true,(378227/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[173, 172, 19],⟨areaIndex (3,8,9),true,(7241/25000)⟩⟩, .regular ⟨.polynomial 30,[217, 12, 214, 201, 39],⟨areaIndex (1,2,5),true,(108983/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(108983/1000000)⟩, ⟨areaIndex (3,8,9),true,(7241/25000)⟩, ⟨areaIndex (3,5,9),true,(378227/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(11357/31250)⟩, ⟨areaIndex (2,3,8),true,(40063/125000)⟩, ⟨areaIndex (1,3,8),true,(322963/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(5677/20000)⟩, ⟨areaIndex (0,4,7),true,(38081/125000)⟩, ⟨areaIndex (0,3,5),true,(315197/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(40697/125000)⟩, ⟨areaIndex (0,1,4),true,(154299/500000)⟩, ⟨areaIndex (0,1,3),true,(38337/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 0,[8, 196, 210, 13, 40],⟨areaIndex (3,5,7),true,(17451/125000)⟩⟩, .regular ⟨.polynomial 31,[13, 16, 183, 0, 34],⟨areaIndex (3,5,8),true,(129599/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 38, 172, 13, 45, 198, 40],⟨areaIndex (0,7,9),true,(149613/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 33, 6, 8, 189, 194, 142],⟨areaIndex (1,8,9),true,(178639/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[213, 7, 5, 41, 48, 186, 143],⟨areaIndex (0,8,9),true,(26433/250000)⟩⟩, .regular ⟨.polynomial 6,[17, 175, 8, 183, 191, 31, 145],⟨areaIndex (2,4,7),true,(69923/500000)⟩⟩,
   .regular ⟨.polynomial 39,[208, 53, 19, 34, 6, 180, 145],⟨areaIndex (1,7,9),true,(29131/250000)⟩⟩, .regular ⟨.polynomial 40,[186, 0, 201, 181, 20, 177, 45],⟨areaIndex (5,7,9),true,(146907/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[49, 176, 187, 35, 193, 9, 147],⟨areaIndex (4,8,9),true,(140577/1000000)⟩⟩, .regular ⟨.polynomial 9,[218, 214, 7],⟨areaIndex (0,3,5),true,(315599/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[220, 7, 184],⟨areaIndex (0,3,9),true,(335613/1000000)⟩⟩, .regular ⟨.polynomial 42,[217, 6, 2],⟨areaIndex (0,4,9),true,(339309/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(339309/1000000)⟩, ⟨areaIndex (0,3,9),true,(335613/1000000)⟩, ⟨areaIndex (0,3,5),true,(315599/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(140577/1000000)⟩, ⟨areaIndex (5,7,9),true,(146907/1000000)⟩, ⟨areaIndex (1,7,9),true,(29131/250000)⟩,
   ⟨areaIndex (2,4,7),true,(69923/500000)⟩, ⟨areaIndex (0,8,9),true,(26433/250000)⟩, ⟨areaIndex (1,8,9),true,(178639/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(149613/1000000)⟩, ⟨areaIndex (3,5,8),true,(129599/1000000)⟩, ⟨areaIndex (3,5,7),true,(17451/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[203, 8, 180],⟨areaIndex (1,5,9),true,(364639/1000000)⟩⟩, .regular ⟨.polynomial 11,[201, 7, 191],⟨areaIndex (2,3,4),true,(162923/500000)⟩⟩,
   .regular ⟨.polynomial 13,[23],⟨areaIndex (0,1,3),false,(84303/125000)⟩⟩, .regular ⟨.polynomial 13,[26],⟨areaIndex (0,3,4),false,(61663/100000)⟩⟩,
   .regular ⟨.polynomial 14,[26],⟨areaIndex (1,3,4),false,(345701/500000)⟩⟩, .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [23, 50] ⟨areaIndex (0,2,5),true,(109889/1000000)⟩,
   .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 49] ⟨areaIndex (1,3,9),true,(30923/250000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 215, 229, 42, 184, 183],⟨areaIndex (0,5,7),false,(708993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 216, 230, 43, 2, 20, 159],⟨areaIndex (2,5,7),false,(626677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 217, 231, 44, 11, 34],⟨areaIndex (3,5,7),true,(139729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[188, 215, 228, 44, 19, 15, 192],⟨areaIndex (7,8,9),true,(2611/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 42, 229, 232, 8, 6],⟨areaIndex (1,3,8),false,(291641/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(291641/500000)⟩, ⟨areaIndex (7,8,9),true,(2611/25000)⟩, ⟨areaIndex (3,5,7),true,(139729/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(626677/1000000)⟩, ⟨areaIndex (0,5,7),false,(708993/1000000)⟩, ⟨areaIndex (1,3,9),true,(30923/250000)⟩,
   ⟨areaIndex (0,2,5),true,(109889/1000000)⟩, ⟨areaIndex (1,3,4),false,(345701/500000)⟩, ⟨areaIndex (0,3,4),false,(61663/100000)⟩,
   ⟨areaIndex (0,1,3),false,(84303/125000)⟩, ⟨areaIndex (2,3,4),true,(162923/500000)⟩, ⟨areaIndex (1,5,9),true,(364639/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 39, 228, 229, 242, 24, 38],⟨areaIndex (1,2,8),true,(95339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[188, 193, 20, 230, 32, 51, 195],⟨areaIndex (4,7,8),true,(118909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[188, 4, 44, 222, 224, 212, 29],⟨areaIndex (2,7,9),true,(118399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[189, 25, 218, 32, 225, 213, 30],⟨areaIndex (2,8,9),true,(181203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 203, 52, 224, 222, 207, 199],⟨areaIndex (4,5,7),true,(3833/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[190, 200, 220, 222, 43, 23, 46],⟨areaIndex (2,7,8),true,(135247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[167, 208, 24, 218, 5, 35, 223],⟨areaIndex (1,7,8),true,(27581/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[170, 9, 48, 219, 249, 42, 246],⟨areaIndex (0,1,7),true,(50873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[171, 30, 214, 36, 250, 43, 247],⟨areaIndex (0,1,8),true,(122773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 48, 3, 215, 45, 11],⟨areaIndex (3,5,8),true,(5187/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[192, 202, 6, 216, 20, 213, 211],⟨areaIndex (3,4,8),true,(139707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[192, 205, 209, 213, 48, 229, 22],⟨areaIndex (1,5,7),true,(43323/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(43323/125000)⟩, ⟨areaIndex (3,4,8),true,(139707/1000000)⟩, ⟨areaIndex (3,5,8),true,(5187/40000)⟩,
   ⟨areaIndex (0,1,8),true,(122773/1000000)⟩, ⟨areaIndex (0,1,7),true,(50873/250000)⟩, ⟨areaIndex (1,7,8),true,(27581/200000)⟩,
   ⟨areaIndex (2,7,8),true,(135247/1000000)⟩, ⟨areaIndex (4,5,7),true,(3833/31250)⟩, ⟨areaIndex (2,8,9),true,(181203/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(118399/1000000)⟩, ⟨areaIndex (4,7,8),true,(118909/1000000)⟩, ⟨areaIndex (1,2,8),true,(95339/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[193, 206, 210, 214, 48, 221, 39],⟨areaIndex (2,5,7),true,(346421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[194, 207, 211, 215, 41, 221, 9],⟨areaIndex (2,7,8),true,(67653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[195, 208, 212, 216, 4, 209, 206],⟨areaIndex (5,7,8),true,(48957/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[179, 31, 213, 17, 241, 39, 237],⟨areaIndex (1,2,7),true,(11861/125000)⟩⟩,
   .regular ⟨.polynomial 18,[215, 1],⟨areaIndex (1,3,5),true,(174441/250000)⟩⟩, .regular ⟨.polynomial 19,[216, 2],⟨areaIndex (2,3,5),true,(174441/250000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 252, 238],⟨areaIndex (0,1,3),true,(97373/250000)⟩⟩, .regular ⟨.polynomial 21,[10, 249, 236],⟨areaIndex (0,1,4),true,(308773/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[253, 250, 9],⟨areaIndex (0,3,4),true,(325707/1000000)⟩⟩, .regular ⟨.polynomial 23,[254, 250, 11],⟨areaIndex (0,3,5),true,(12627/40000)⟩⟩,
   .regular ⟨.polynomial 24,[252, 250, 20],⟨areaIndex (0,4,7),true,(304909/1000000)⟩⟩, .regular ⟨.polynomial 25,[252, 251, 8],⟨areaIndex (0,5,7),true,(141957/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(141957/500000)⟩, ⟨areaIndex (0,4,7),true,(304909/1000000)⟩, ⟨areaIndex (0,3,5),true,(12627/40000)⟩,
   ⟨areaIndex (0,3,4),true,(325707/1000000)⟩, ⟨areaIndex (0,1,4),true,(308773/1000000)⟩, ⟨areaIndex (0,1,3),true,(97373/250000)⟩,
   ⟨areaIndex (2,3,5),true,(174441/250000)⟩, ⟨areaIndex (1,3,5),true,(174441/250000)⟩, ⟨areaIndex (1,2,7),true,(11861/125000)⟩,
   ⟨areaIndex (5,7,8),true,(48957/500000)⟩, ⟨areaIndex (2,7,8),true,(67653/500000)⟩, ⟨areaIndex (2,5,7),true,(346421/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[244, 17, 223],⟨areaIndex (1,3,8),true,(64781/200000)⟩⟩, .regular ⟨.polynomial 27,[237, 11, 224],⟨areaIndex (2,3,8),true,(160653/500000)⟩⟩,
   .regular ⟨.polynomial 28,[232, 22, 218],⟨areaIndex (2,5,9),true,(367203/1000000)⟩⟩, .regular ⟨.polynomial 29,[29, 225, 43],⟨areaIndex (3,5,9),true,(94909/250000)⟩⟩,
   .regular ⟨.polynomial 37,[227, 226, 29],⟨areaIndex (3,8,9),true,(7261/25000)⟩⟩, .regular ⟨.polynomial 30,[271, 12, 268, 255, 38],⟨areaIndex (1,2,5),true,(54521/500000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 250, 264, 13, 39],⟨areaIndex (3,5,7),true,(34937/250000)⟩⟩, .regular ⟨.polynomial 31,[13, 16, 237, 0, 34],⟨areaIndex (3,5,8),true,(129759/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 37, 226, 13, 44, 252, 39],⟨areaIndex (0,7,9),true,(76289/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 32, 6, 8, 243, 248, 196],⟨areaIndex (1,8,9),true,(7223/40000)⟩⟩,
   .regular ⟨.polynomial 38,[267, 7, 5, 40, 47, 240, 197],⟨areaIndex (0,8,9),true,(26813/250000)⟩⟩, .regular ⟨.polynomial 6,[17, 229, 8, 237, 245, 30, 199],⟨areaIndex (2,4,7),true,(140317/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(140317/1000000)⟩, ⟨areaIndex (0,8,9),true,(26813/250000)⟩, ⟨areaIndex (1,8,9),true,(7223/40000)⟩,
   ⟨areaIndex (0,7,9),true,(76289/500000)⟩, ⟨areaIndex (3,5,8),true,(129759/1000000)⟩, ⟨areaIndex (3,5,7),true,(34937/250000)⟩,
   ⟨areaIndex (1,2,5),true,(54521/500000)⟩, ⟨areaIndex (3,8,9),true,(7261/25000)⟩, ⟨areaIndex (3,5,9),true,(94909/250000)⟩,
   ⟨areaIndex (2,5,9),true,(367203/1000000)⟩, ⟨areaIndex (2,3,8),true,(160653/500000)⟩, ⟨areaIndex (1,3,8),true,(64781/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[262, 52, 19, 33, 6, 234, 199],⟨areaIndex (1,7,9),true,(117329/1000000)⟩⟩, .regular ⟨.polynomial 40,[240, 0, 255, 235, 20, 231, 44],⟨areaIndex (5,7,9),true,(29433/200000)⟩⟩,
   .regular ⟨.polynomial 41,[48, 230, 241, 34, 247, 9, 201],⟨areaIndex (4,8,9),true,(35333/250000)⟩⟩, .regular ⟨.polynomial 9,[272, 268, 7],⟨areaIndex (0,3,5),true,(315759/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[274, 7, 238],⟨areaIndex (0,3,9),true,(169289/500000)⟩⟩, .regular ⟨.polynomial 42,[271, 6, 2],⟨areaIndex (0,4,9),true,(21349/62500)⟩⟩,
   .regular ⟨.polynomial 10,[257, 8, 234],⟨areaIndex (1,5,9),true,(14663/40000)⟩⟩, .regular ⟨.polynomial 11,[255, 7, 245],⟨areaIndex (2,3,4),true,(326317/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[23],⟨areaIndex (0,1,3),false,(674293/1000000)⟩⟩, .regular ⟨.polynomial 13,[26],⟨areaIndex (0,3,4),false,(152627/250000)⟩⟩,
   .regular ⟨.polynomial 14,[26],⟨areaIndex (1,3,4),false,(691227/1000000)⟩⟩, .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [23, 50] ⟨areaIndex (0,2,5),true,(109991/1000000)⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(109991/1000000)⟩, ⟨areaIndex (1,3,4),false,(691227/1000000)⟩, ⟨areaIndex (0,3,4),false,(152627/250000)⟩,
   ⟨areaIndex (0,1,3),false,(674293/1000000)⟩, ⟨areaIndex (2,3,4),true,(326317/1000000)⟩, ⟨areaIndex (1,5,9),true,(14663/40000)⟩,
   ⟨areaIndex (0,4,9),true,(21349/62500)⟩, ⟨areaIndex (0,3,9),true,(169289/500000)⟩, ⟨areaIndex (0,3,5),true,(315759/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(35333/250000)⟩, ⟨areaIndex (5,7,9),true,(29433/200000)⟩, ⟨areaIndex (1,7,9),true,(117329/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 48] ⟨areaIndex (1,3,9),true,(3121/25000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 269, 283, 41, 238, 237],⟨areaIndex (0,5,7),false,(4431/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 270, 284, 42, 2, 20, 213],⟨areaIndex (2,5,7),false,(3133/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 271, 285, 43, 11, 34],⟨areaIndex (3,5,7),true,(139787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[242, 269, 282, 43, 19, 15, 246],⟨areaIndex (7,8,9),true,(104979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 42, 283, 286, 8, 6],⟨areaIndex (1,3,8),false,(72757/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 39, 282, 283, 296, 24, 38],⟨areaIndex (1,2,8),true,(11919/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[242, 247, 20, 284, 32, 50, 249],⟨areaIndex (4,7,8),true,(23801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[242, 4, 44, 276, 278, 266, 29],⟨areaIndex (2,7,9),true,(59377/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[243, 25, 272, 32, 279, 267, 30],⟨areaIndex (2,8,9),true,(182697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 257, 51, 278, 276, 261, 253],⟨areaIndex (4,5,7),true,(61359/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[244, 254, 274, 276, 43, 23, 46],⟨areaIndex (2,7,8),true,(16939/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(16939/125000)⟩, ⟨areaIndex (4,5,7),true,(61359/500000)⟩, ⟨areaIndex (2,8,9),true,(182697/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(59377/500000)⟩, ⟨areaIndex (4,7,8),true,(23801/200000)⟩, ⟨areaIndex (1,2,8),true,(11919/125000)⟩,
   ⟨areaIndex (1,3,8),false,(72757/125000)⟩, ⟨areaIndex (7,8,9),true,(104979/1000000)⟩, ⟨areaIndex (3,5,7),true,(139787/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(3133/5000)⟩, ⟨areaIndex (0,5,7),false,(4431/6250)⟩, ⟨areaIndex (1,3,9),true,(3121/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[221, 262, 24, 272, 5, 35, 277],⟨areaIndex (1,7,8),true,(432/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[224, 9, 48, 273, 303, 42, 300],⟨areaIndex (0,1,7),true,(103121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[225, 30, 268, 36, 304, 43, 301],⟨areaIndex (0,1,8),true,(123401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 48, 3, 269, 45, 11],⟨areaIndex (3,5,8),true,(129781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[246, 256, 6, 270, 20, 267, 265],⟨areaIndex (3,4,8),true,(139759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[246, 259, 263, 267, 48, 283, 22],⟨areaIndex (1,5,7),true,(86713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[247, 260, 264, 268, 48, 275, 39],⟨areaIndex (2,5,7),true,(43367/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[248, 261, 265, 269, 41, 275, 9],⟨areaIndex (2,7,8),true,(67807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[249, 262, 266, 270, 4, 263, 260],⟨areaIndex (5,7,8),true,(12241/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[233, 31, 267, 17, 295, 39, 291],⟨areaIndex (1,2,7),true,(18979/200000)⟩⟩,
   .regular ⟨.polynomial 18,[269, 1],⟨areaIndex (1,3,5),true,(348889/500000)⟩⟩, .regular ⟨.polynomial 19,[270, 2],⟨areaIndex (2,3,5),true,(348889/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(348889/500000)⟩, ⟨areaIndex (1,3,5),true,(348889/500000)⟩, ⟨areaIndex (1,2,7),true,(18979/200000)⟩,
   ⟨areaIndex (5,7,8),true,(12241/125000)⟩, ⟨areaIndex (2,7,8),true,(67807/500000)⟩, ⟨areaIndex (2,5,7),true,(43367/125000)⟩,
   ⟨areaIndex (1,5,7),true,(86713/250000)⟩, ⟨areaIndex (3,4,8),true,(139759/1000000)⟩, ⟨areaIndex (3,5,8),true,(129781/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(123401/1000000)⟩, ⟨areaIndex (0,1,7),true,(103121/500000)⟩, ⟨areaIndex (1,7,8),true,(432/3125)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[10, 306, 292],⟨areaIndex (0,1,3),true,(196121/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 303, 290],⟨areaIndex (0,1,4),true,(309401/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[307, 304, 9],⟨areaIndex (0,3,4),true,(325759/1000000)⟩⟩, .regular ⟨.polynomial 23,[308, 304, 11],⟨areaIndex (0,3,5),true,(315781/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[306, 304, 20],⟨areaIndex (0,4,7),true,(61001/200000)⟩⟩, .regular ⟨.polynomial 25,[306, 305, 8],⟨areaIndex (0,5,7),true,(35491/125000)⟩⟩,
   .regular ⟨.polynomial 26,[298, 17, 277],⟨areaIndex (1,3,8),true,(4053/12500)⟩⟩, .regular ⟨.polynomial 27,[291, 11, 278],⟨areaIndex (2,3,8),true,(160807/500000)⟩⟩,
   .regular ⟨.polynomial 28,[286, 22, 272],⟨areaIndex (2,5,9),true,(368697/1000000)⟩⟩, .regular ⟨.polynomial 29,[29, 279, 43],⟨areaIndex (3,5,9),true,(23747/62500)⟩⟩,
   .regular ⟨.polynomial 37,[281, 280, 29],⟨areaIndex (3,8,9),true,(290979/1000000)⟩⟩, .regular ⟨.polynomial 30,[325, 12, 322, 309, 38],⟨areaIndex (1,2,5),true,(21813/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(21813/200000)⟩, ⟨areaIndex (3,8,9),true,(290979/1000000)⟩, ⟨areaIndex (3,5,9),true,(23747/62500)⟩,
   ⟨areaIndex (2,5,9),true,(368697/1000000)⟩, ⟨areaIndex (2,3,8),true,(160807/500000)⟩, ⟨areaIndex (1,3,8),true,(4053/12500)⟩,
   ⟨areaIndex (0,5,7),true,(35491/125000)⟩, ⟨areaIndex (0,4,7),true,(61001/200000)⟩, ⟨areaIndex (0,3,5),true,(315781/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(325759/1000000)⟩, ⟨areaIndex (0,1,4),true,(309401/1000000)⟩, ⟨areaIndex (0,1,3),true,(196121/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 0,[8, 304, 318, 13, 39],⟨areaIndex (3,5,7),true,(8737/62500)⟩⟩, .regular ⟨.polynomial 31,[13, 16, 291, 0, 34],⟨areaIndex (3,5,8),true,(129799/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 37, 280, 13, 44, 306, 39],⟨areaIndex (0,7,9),true,(153817/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 32, 6, 8, 297, 302, 250],⟨areaIndex (1,8,9),true,(181283/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[321, 7, 5, 40, 47, 294, 251],⟨areaIndex (0,8,9),true,(107807/1000000)⟩⟩, .regular ⟨.polynomial 6,[17, 283, 8, 291, 299, 30, 253],⟨areaIndex (2,4,7),true,(70251/500000)⟩⟩,
   .regular ⟨.polynomial 39,[316, 52, 19, 33, 6, 288, 253],⟨areaIndex (1,7,9),true,(117633/1000000)⟩⟩, .regular ⟨.polynomial 40,[294, 0, 309, 289, 20, 285, 44],⟨areaIndex (5,7,9),true,(29449/200000)⟩⟩,
   .regular ⟨.polynomial 41,[48, 284, 295, 34, 301, 9, 255],⟨areaIndex (4,8,9),true,(141699/1000000)⟩⟩, .regular ⟨.polynomial 9,[326, 322, 7],⟨areaIndex (0,3,5),true,(315799/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[328, 7, 292],⟨areaIndex (0,3,9),true,(339817/1000000)⟩⟩, .regular ⟨.polynomial 42,[325, 6, 2],⟨areaIndex (0,4,9),true,(171253/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(171253/500000)⟩, ⟨areaIndex (0,3,9),true,(339817/1000000)⟩, ⟨areaIndex (0,3,5),true,(315799/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(141699/1000000)⟩, ⟨areaIndex (5,7,9),true,(29449/200000)⟩, ⟨areaIndex (1,7,9),true,(117633/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(70251/500000)⟩, ⟨areaIndex (0,8,9),true,(107807/1000000)⟩, ⟨areaIndex (1,8,9),true,(181283/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(153817/1000000)⟩, ⟨areaIndex (3,5,8),true,(129799/1000000)⟩, ⟨areaIndex (3,5,7),true,(8737/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 10,[311, 8, 288],⟨areaIndex (1,5,9),true,(367283/1000000)⟩⟩, .regular ⟨.polynomial 11,[309, 7, 299],⟨areaIndex (2,3,4),true,(163251/500000)⟩⟩,
   .regular ⟨.polynomial 13,[23],⟨areaIndex (0,1,3),false,(674241/1000000)⟩⟩, .regular ⟨.polynomial 13,[26],⟨areaIndex (0,3,4),false,(303879/500000)⟩⟩,
   .regular ⟨.polynomial 14,[26],⟨areaIndex (1,3,4),false,(690599/1000000)⟩⟩, .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [23, 50] ⟨areaIndex (0,2,5),true,(55009/500000)⟩,
   .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 48] ⟨areaIndex (1,3,9),true,(6271/50000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 323, 337, 41, 292, 291],⟨areaIndex (0,5,7),false,(354473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 324, 338, 42, 2, 20, 267],⟨areaIndex (2,5,7),false,(156643/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 325, 339, 43, 11, 34],⟨areaIndex (3,5,7),true,(27961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[296, 323, 336, 43, 19, 15, 300],⟨areaIndex (7,8,9),true,(105199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 42, 337, 340, 8, 6],⟨areaIndex (1,3,8),false,(581161/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(581161/1000000)⟩, ⟨areaIndex (7,8,9),true,(105199/1000000)⟩, ⟨areaIndex (3,5,7),true,(27961/200000)⟩,
   ⟨areaIndex (2,5,7),false,(156643/250000)⟩, ⟨areaIndex (0,5,7),false,(354473/500000)⟩, ⟨areaIndex (1,3,9),true,(6271/50000)⟩,
   ⟨areaIndex (0,2,5),true,(55009/500000)⟩, ⟨areaIndex (1,3,4),false,(690599/1000000)⟩, ⟨areaIndex (0,3,4),false,(303879/500000)⟩,
   ⟨areaIndex (0,1,3),false,(674241/1000000)⟩, ⟨areaIndex (2,3,4),true,(163251/500000)⟩, ⟨areaIndex (1,5,9),true,(367283/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 39, 336, 337, 350, 24, 38],⟨areaIndex (1,2,8),true,(23839/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[296, 301, 20, 338, 32, 50, 303],⟨areaIndex (4,7,8),true,(119041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[296, 4, 44, 330, 332, 320, 29],⟨areaIndex (2,7,9),true,(59447/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[297, 25, 326, 32, 333, 321, 30],⟨areaIndex (2,8,9),true,(183279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 311, 51, 332, 330, 315, 307],⟨areaIndex (4,5,7),true,(30691/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[274, 315, 23, 325, 4, 34, 330],⟨areaIndex (1,7,8),true,(27673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[277, 8, 47, 326, 356, 41, 353],⟨areaIndex (0,1,7),true,(103731/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[278, 29, 321, 35, 357, 42, 354],⟨areaIndex (0,1,8),true,(123683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 47, 48, 322, 44, 10],⟨areaIndex (3,5,8),true,(129807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[299, 309, 5, 323, 19, 320, 318],⟨areaIndex (3,4,8),true,(6989/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[299, 312, 316, 320, 47, 336, 21],⟨areaIndex (1,5,7),true,(346949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[300, 313, 317, 321, 47, 328, 38],⟨areaIndex (2,5,7),true,(173569/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(173569/500000)⟩, ⟨areaIndex (1,5,7),true,(346949/1000000)⟩, ⟨areaIndex (3,4,8),true,(6989/50000)⟩,
   ⟨areaIndex (3,5,8),true,(129807/1000000)⟩, ⟨areaIndex (0,1,8),true,(123683/1000000)⟩, ⟨areaIndex (0,1,7),true,(103731/500000)⟩,
   ⟨areaIndex (1,7,8),true,(27673/200000)⟩, ⟨areaIndex (4,5,7),true,(30691/250000)⟩, ⟨areaIndex (2,8,9),true,(183279/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(59447/500000)⟩, ⟨areaIndex (4,7,8),true,(119041/1000000)⟩, ⟨areaIndex (1,2,8),true,(23839/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[301, 314, 318, 322, 40, 328, 8],⟨areaIndex (2,7,8),true,(135733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[302, 315, 319, 323, 4, 316, 313],⟨areaIndex (5,7,8),true,(24483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[286, 30, 320, 16, 348, 38, 344],⟨areaIndex (1,2,7),true,(47449/500000)⟩⟩, .regular ⟨.polynomial 18,[322, 1],⟨areaIndex (1,3,5),true,(348891/500000)⟩⟩,
   .regular ⟨.polynomial 19,[323, 2],⟨areaIndex (2,3,5),true,(348891/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 359, 345],⟨areaIndex (0,1,3),true,(196731/500000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 356, 343],⟨areaIndex (0,1,4),true,(309683/1000000)⟩⟩, .regular ⟨.polynomial 22,[360, 357, 9],⟨areaIndex (0,3,4),true,(16289/50000)⟩⟩,
   .regular ⟨.polynomial 23,[361, 357, 11],⟨areaIndex (0,3,5),true,(315807/1000000)⟩⟩, .regular ⟨.polynomial 24,[359, 357, 19],⟨areaIndex (0,4,7),true,(305041/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[359, 358, 8],⟨areaIndex (0,5,7),true,(70983/250000)⟩⟩, .regular ⟨.polynomial 26,[351, 17, 330],⟨areaIndex (1,3,8),true,(64873/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(64873/200000)⟩, ⟨areaIndex (0,5,7),true,(70983/250000)⟩, ⟨areaIndex (0,4,7),true,(305041/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(315807/1000000)⟩, ⟨areaIndex (0,3,4),true,(16289/50000)⟩, ⟨areaIndex (0,1,4),true,(309683/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(196731/500000)⟩, ⟨areaIndex (2,3,5),true,(348891/500000)⟩, ⟨areaIndex (1,3,5),true,(348891/500000)⟩,
   ⟨areaIndex (1,2,7),true,(47449/500000)⟩, ⟨areaIndex (5,7,8),true,(24483/250000)⟩, ⟨areaIndex (2,7,8),true,(135733/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 27,[344, 11, 331],⟨areaIndex (2,3,8),true,(321733/1000000)⟩⟩, .regular ⟨.polynomial 28,[339, 21, 325],⟨areaIndex (2,5,9),true,(369279/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[28, 332, 42],⟨areaIndex (3,5,9),true,(7601/20000)⟩⟩, .regular ⟨.polynomial 37,[334, 333, 28],⟨areaIndex (3,8,9),true,(291199/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[378, 12, 375, 362, 37],⟨areaIndex (1,2,5),true,(54537/500000)⟩⟩, .regular ⟨.polynomial 0,[8, 357, 371, 13, 38],⟨areaIndex (3,5,7),true,(139807/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 16, 344, 0, 33],⟨areaIndex (3,5,8),true,(129813/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 36, 333, 13, 43, 359, 38],⟨areaIndex (0,7,9),true,(38627/250000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 31, 6, 8, 350, 355, 303],⟨areaIndex (1,8,9),true,(90777/500000)⟩⟩, .regular ⟨.polynomial 38,[374, 7, 5, 39, 46, 347, 304],⟨areaIndex (0,8,9),true,(108029/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 336, 8, 344, 352, 29, 306],⟨areaIndex (2,4,7),true,(140577/1000000)⟩⟩, .regular ⟨.polynomial 39,[369, 51, 19, 32, 6, 341, 306],⟨areaIndex (1,7,9),true,(471/4000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(471/4000)⟩, ⟨areaIndex (2,4,7),true,(140577/1000000)⟩, ⟨areaIndex (0,8,9),true,(108029/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(90777/500000)⟩, ⟨areaIndex (0,7,9),true,(38627/250000)⟩, ⟨areaIndex (3,5,8),true,(129813/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(139807/1000000)⟩, ⟨areaIndex (1,2,5),true,(54537/500000)⟩, ⟨areaIndex (3,8,9),true,(291199/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(7601/20000)⟩, ⟨areaIndex (2,5,9),true,(369279/1000000)⟩, ⟨areaIndex (2,3,8),true,(321733/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 40,[347, 0, 362, 342, 20, 338, 43],⟨areaIndex (5,7,9),true,(29479/200000)⟩⟩, .regular ⟨.polynomial 41,[47, 337, 348, 33, 354, 9, 308],⟨areaIndex (4,8,9),true,(28369/200000)⟩⟩,
   .regular ⟨.polynomial 9,[379, 375, 7],⟨areaIndex (0,3,5),true,(315813/1000000)⟩⟩, .regular ⟨.polynomial 35,[381, 7, 345],⟨areaIndex (0,3,9),true,(85127/250000)⟩⟩,
   .regular ⟨.polynomial 42,[378, 6, 2],⟨areaIndex (0,4,9),true,(171437/500000)⟩⟩, .regular ⟨.polynomial 10,[364, 8, 341],⟨areaIndex (1,5,9),true,(183777/500000)⟩⟩,
   .regular ⟨.polynomial 11,[362, 7, 352],⟨areaIndex (2,3,4),true,(326577/1000000)⟩⟩, .regular ⟨.polynomial 13,[23],⟨areaIndex (0,1,3),false,(33711/50000)⟩⟩,
   .regular ⟨.polynomial 13,[26],⟨areaIndex (0,3,4),false,(303269/500000)⟩⟩, .regular ⟨.polynomial 14,[26],⟨areaIndex (1,3,4),false,(690317/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [23, 49] ⟨areaIndex (0,2,5),true,(110027/1000000)⟩, .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 47] ⟨areaIndex (1,3,9),true,(12577/100000)⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(12577/100000)⟩, ⟨areaIndex (0,2,5),true,(110027/1000000)⟩, ⟨areaIndex (1,3,4),false,(690317/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(303269/500000)⟩, ⟨areaIndex (0,1,3),false,(33711/50000)⟩, ⟨areaIndex (2,3,4),true,(326577/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(183777/500000)⟩, ⟨areaIndex (0,4,9),true,(171437/500000)⟩, ⟨areaIndex (0,3,9),true,(85127/250000)⟩,
   ⟨areaIndex (0,3,5),true,(315813/1000000)⟩, ⟨areaIndex (4,8,9),true,(28369/200000)⟩, ⟨areaIndex (5,7,9),true,(29479/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 376, 390, 41, 345, 344],⟨areaIndex (0,5,7),false,(708941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 377, 391, 42, 2, 20, 320],⟨areaIndex (2,5,7),false,(1958/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 378, 392, 43, 11, 34],⟨areaIndex (3,5,7),true,(34953/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[349, 376, 389, 43, 19, 15, 353],⟨areaIndex (7,8,9),true,(52657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 42, 390, 393, 8, 6],⟨areaIndex (1,3,8),false,(290381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 39, 389, 390, 403, 24, 38],⟨areaIndex (1,2,8),true,(95357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[349, 354, 20, 391, 32, 49, 356],⟨areaIndex (4,7,8),true,(59529/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[349, 4, 44, 383, 385, 373, 29],⟨areaIndex (2,7,9),true,(118949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[350, 25, 379, 32, 386, 374, 30],⟨areaIndex (2,8,9),true,(11469/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 364, 51, 385, 383, 368, 360],⟨areaIndex (4,5,7),true,(24557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[327, 368, 23, 378, 4, 34, 383],⟨areaIndex (1,7,8),true,(69207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[330, 8, 47, 379, 409, 41, 406],⟨areaIndex (0,1,7),true,(51999/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(51999/250000)⟩, ⟨areaIndex (1,7,8),true,(69207/500000)⟩, ⟨areaIndex (4,5,7),true,(24557/200000)⟩,
   ⟨areaIndex (2,8,9),true,(11469/62500)⟩, ⟨areaIndex (2,7,9),true,(118949/1000000)⟩, ⟨areaIndex (4,7,8),true,(59529/500000)⟩,
   ⟨areaIndex (1,2,8),true,(95357/1000000)⟩, ⟨areaIndex (1,3,8),false,(290381/500000)⟩, ⟨areaIndex (7,8,9),true,(52657/500000)⟩,
   ⟨areaIndex (3,5,7),true,(34953/250000)⟩, ⟨areaIndex (2,5,7),false,(1958/3125)⟩, ⟨areaIndex (0,5,7),false,(708941/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[331, 29, 374, 35, 410, 42, 407],⟨areaIndex (0,1,8),true,(3869/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 47, 48, 375, 44, 10],⟨areaIndex (3,5,8),true,(16227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[352, 362, 5, 376, 19, 373, 371],⟨areaIndex (3,4,8),true,(34947/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[352, 365, 369, 373, 47, 389, 21],⟨areaIndex (1,5,7),true,(69397/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[353, 366, 370, 374, 47, 381, 38],⟨areaIndex (2,5,7),true,(347217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[354, 367, 371, 375, 40, 381, 8],⟨areaIndex (2,7,8),true,(135779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[355, 368, 372, 376, 4, 369, 366],⟨areaIndex (5,7,8),true,(97933/1000000)⟩⟩, .regular ⟨.polynomial 18,[374, 0],⟨areaIndex (1,3,5),true,(697783/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[375, 1],⟨areaIndex (2,3,5),true,(697783/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 411, 397],⟨areaIndex (0,1,3),true,(98499/250000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 408, 395],⟨areaIndex (0,1,4),true,(19363/62500)⟩⟩, .regular ⟨.polynomial 22,[412, 409, 8],⟨areaIndex (0,3,4),true,(81447/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(81447/250000)⟩, ⟨areaIndex (0,1,4),true,(19363/62500)⟩, ⟨areaIndex (0,1,3),true,(98499/250000)⟩,
   ⟨areaIndex (2,3,5),true,(697783/1000000)⟩, ⟨areaIndex (1,3,5),true,(697783/1000000)⟩, ⟨areaIndex (5,7,8),true,(97933/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(135779/1000000)⟩, ⟨areaIndex (2,5,7),true,(347217/1000000)⟩, ⟨areaIndex (1,5,7),true,(69397/200000)⟩,
   ⟨areaIndex (3,4,8),true,(34947/250000)⟩, ⟨areaIndex (3,5,8),true,(16227/125000)⟩, ⟨areaIndex (0,1,8),true,(3869/31250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 24,[410, 408, 17],⟨areaIndex (0,4,7),true,(152529/500000)⟩⟩, .regular ⟨.polynomial 25,[410, 409, 6],⟨areaIndex (0,5,7),true,(283933/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[402, 15, 381],⟨areaIndex (1,3,8),true,(162207/500000)⟩⟩, .regular ⟨.polynomial 27,[395, 9, 382],⟨areaIndex (2,3,8),true,(321779/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[390, 19, 376],⟨areaIndex (2,5,9),true,(11547/31250)⟩⟩, .regular ⟨.polynomial 29,[26, 383, 40],⟨areaIndex (3,5,9),true,(380207/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[385, 384, 26],⟨areaIndex (3,8,9),true,(145657/500000)⟩⟩, .regular ⟨.polynomial 30,[429, 11, 426, 413, 35],⟨areaIndex (1,2,5),true,(54539/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 13, 394, 29, 30],⟨areaIndex (3,5,8),true,(129817/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 33, 383, 11, 40, 409, 35],⟨areaIndex (0,7,9),true,(3097/20000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 28, 5, 7, 400, 405, 353],⟨areaIndex (1,8,9),true,(22709/125000)⟩⟩, .regular ⟨.polynomial 38,[424, 6, 4, 36, 43, 397, 354],⟨areaIndex (0,8,9),true,(5407/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(5407/50000)⟩, ⟨areaIndex (1,8,9),true,(22709/125000)⟩, ⟨areaIndex (0,7,9),true,(3097/20000)⟩,
   ⟨areaIndex (3,5,8),true,(129817/1000000)⟩, ⟨areaIndex (1,2,5),true,(54539/500000)⟩, ⟨areaIndex (3,8,9),true,(145657/500000)⟩,
   ⟨areaIndex (3,5,9),true,(380207/1000000)⟩, ⟨areaIndex (2,5,9),true,(11547/31250)⟩, ⟨areaIndex (2,3,8),true,(321779/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(162207/500000)⟩, ⟨areaIndex (0,5,7),true,(283933/1000000)⟩, ⟨areaIndex (0,4,7),true,(152529/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 6,[15, 386, 7, 394, 402, 26, 356],⟨areaIndex (2,4,7),true,(70303/500000)⟩⟩, .regular ⟨.polynomial 39,[419, 48, 17, 29, 5, 391, 356],⟨areaIndex (1,7,9),true,(7363/62500)⟩⟩,
   .regular ⟨.polynomial 40,[397, 0, 412, 392, 18, 388, 40],⟨areaIndex (5,7,9),true,(18433/125000)⟩⟩, .regular ⟨.polynomial 9,[428, 424, 6],⟨areaIndex (0,3,5),true,(315817/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[430, 6, 394],⟨areaIndex (0,3,9),true,(6817/20000)⟩⟩, .regular ⟨.polynomial 10,[412, 6, 389],⟨areaIndex (1,5,9),true,(45959/125000)⟩⟩,
   .regular ⟨.polynomial 11,[410, 5, 400],⟨areaIndex (2,3,4),true,(163303/500000)⟩⟩, .regular ⟨.polynomial 13,[19],⟨areaIndex (0,1,3),false,(168553/250000)⟩⟩,
   .regular ⟨.polynomial 13,[22],⟨areaIndex (0,3,4),false,(151501/250000)⟩⟩, .regular ⟨.polynomial 14,[22],⟨areaIndex (1,3,4),false,(43137/62500)⟩⟩,
   .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [20, 44] ⟨areaIndex (0,2,5),true,(110031/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 423, 437, 35, 0, 15, 366],⟨areaIndex (2,5,7),false,(156639/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(156639/250000)⟩, ⟨areaIndex (0,2,5),true,(110031/1000000)⟩, ⟨areaIndex (1,3,4),false,(43137/62500)⟩,
   ⟨areaIndex (0,3,4),false,(151501/250000)⟩, ⟨areaIndex (0,1,3),false,(168553/250000)⟩, ⟨areaIndex (2,3,4),true,(163303/500000)⟩,
   ⟨areaIndex (1,5,9),true,(45959/125000)⟩, ⟨areaIndex (0,3,9),true,(6817/20000)⟩, ⟨areaIndex (0,3,5),true,(315817/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(18433/125000)⟩, ⟨areaIndex (1,7,9),true,(7363/62500)⟩, ⟨areaIndex (2,4,7),true,(70303/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[4, 424, 438, 36, 8, 28],⟨areaIndex (3,5,7),true,(69907/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[395, 422, 435, 36, 15, 11, 399],⟨areaIndex (7,8,9),true,(105371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 35, 436, 439, 6, 4],⟨areaIndex (1,3,8),false,(580587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[394, 399, 15, 436, 26, 41, 401],⟨areaIndex (4,7,8),true,(59533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[394, 3, 36, 428, 430, 418, 23],⟨areaIndex (2,7,9),true,(11897/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[395, 20, 424, 26, 431, 419, 24],⟨areaIndex (2,8,9),true,(22949/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[3, 409, 43, 430, 428, 413, 405],⟨areaIndex (4,5,7),true,(122793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[374, 6, 38, 423, 453, 33, 450],⟨areaIndex (0,1,7),true,(208227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[375, 23, 418, 28, 454, 34, 451],⟨areaIndex (0,1,8),true,(61931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 38, 39, 419, 36, 8],⟨areaIndex (3,5,8),true,(64909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[396, 406, 4, 420, 15, 417, 415],⟨areaIndex (3,4,8),true,(8737/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[396, 409, 413, 417, 39, 433, 17],⟨areaIndex (1,5,7),true,(347001/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(347001/1000000)⟩, ⟨areaIndex (3,4,8),true,(8737/62500)⟩, ⟨areaIndex (3,5,8),true,(64909/500000)⟩,
   ⟨areaIndex (0,1,8),true,(61931/500000)⟩, ⟨areaIndex (0,1,7),true,(208227/1000000)⟩, ⟨areaIndex (4,5,7),true,(122793/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(22949/125000)⟩, ⟨areaIndex (2,7,9),true,(11897/100000)⟩, ⟨areaIndex (4,7,8),true,(59533/500000)⟩,
   ⟨areaIndex (1,3,8),false,(580587/1000000)⟩, ⟨areaIndex (7,8,9),true,(105371/1000000)⟩, ⟨areaIndex (3,5,7),true,(69907/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[397, 410, 414, 418, 39, 425, 31],⟨areaIndex (2,5,7),true,(347247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[398, 411, 415, 419, 33, 425, 7],⟨areaIndex (2,7,8),true,(135797/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 452, 438],⟨areaIndex (0,1,3),true,(394227/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 449, 436],⟨areaIndex (0,1,4),true,(154931/500000)⟩⟩,
   .regular ⟨.polynomial 22,[453, 450, 5],⟨areaIndex (0,3,4),true,(10181/31250)⟩⟩, .regular ⟨.polynomial 23,[454, 450, 7],⟨areaIndex (0,3,5),true,(157909/500000)⟩⟩,
   .regular ⟨.polynomial 24,[452, 450, 14],⟨areaIndex (0,4,7),true,(152533/500000)⟩⟩, .regular ⟨.polynomial 28,[429, 13, 415],⟨areaIndex (2,5,9),true,(46199/125000)⟩⟩,
   .regular ⟨.polynomial 37,[423, 422, 18],⟨areaIndex (3,8,9),true,(291371/1000000)⟩⟩, .regular ⟨.polynomial 30,[467, 49, 464, 451, 25],⟨areaIndex (1,2,5),true,(109079/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[459, 2, 1, 23, 29, 432, 389],⟨areaIndex (0,8,9),true,(3381/31250)⟩⟩, .regular ⟨.polynomial 39,[453, 32, 51, 18, 1, 425, 390],⟨areaIndex (1,7,9),true,(14729/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(14729/125000)⟩, ⟨areaIndex (0,8,9),true,(3381/31250)⟩, ⟨areaIndex (1,2,5),true,(109079/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(291371/1000000)⟩, ⟨areaIndex (2,5,9),true,(46199/125000)⟩, ⟨areaIndex (0,4,7),true,(152533/500000)⟩,
   ⟨areaIndex (0,3,5),true,(157909/500000)⟩, ⟨areaIndex (0,3,4),true,(10181/31250)⟩, ⟨areaIndex (0,1,4),true,(154931/500000)⟩,
   ⟨areaIndex (0,1,3),true,(394227/1000000)⟩, ⟨areaIndex (2,7,8),true,(135797/1000000)⟩, ⟨areaIndex (2,5,7),true,(347247/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 40,[431, 0, 446, 426, 52, 422, 26],⟨areaIndex (5,7,9),true,(73747/500000)⟩⟩, .regular ⟨.polynomial 41,[30, 421, 432, 19, 438, 4, 392],⟨areaIndex (4,8,9),true,(141941/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[460, 3, 0],⟨areaIndex (0,4,9),true,(343133/1000000)⟩⟩, .regular ⟨.polynomial 13,[10],⟨areaIndex (0,1,3),false,(21069/31250)⟩⟩,
   .regular ⟨.polynomial 14,[12],⟨areaIndex (1,3,4),false,(345069/500000)⟩⟩, .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [51, 29] ⟨areaIndex (0,2,5),true,(6877/62500)⟩,
   .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [9, 27] ⟨areaIndex (1,3,9),true,(15751/125000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 455, 469, 23, 1, 9, 398],⟨areaIndex (2,5,7),false,(313277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[4, 456, 470, 24, 14, 60],⟨areaIndex (3,5,7),true,(27963/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[424, 429, 10, 466, 14, 26, 431],⟨areaIndex (4,7,8),true,(11907/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[424, 1, 22, 458, 460, 448, 14],⟨areaIndex (2,7,9),true,(59489/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[402, 2, 22, 451, 481, 20, 478],⟨areaIndex (0,1,7),true,(8333/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(8333/40000)⟩, ⟨areaIndex (2,7,9),true,(59489/500000)⟩, ⟨areaIndex (4,7,8),true,(11907/100000)⟩,
   ⟨areaIndex (3,5,7),true,(27963/200000)⟩, ⟨areaIndex (2,5,7),false,(313277/500000)⟩, ⟨areaIndex (1,3,9),true,(15751/125000)⟩,
   ⟨areaIndex (0,2,5),true,(6877/62500)⟩, ⟨areaIndex (1,3,4),false,(345069/500000)⟩, ⟨areaIndex (0,1,3),false,(21069/31250)⟩,
   ⟨areaIndex (0,4,9),true,(343133/1000000)⟩, ⟨areaIndex (4,8,9),true,(141941/1000000)⟩, ⟨areaIndex (5,7,9),true,(73747/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 65, 22, 446, 63, 3],⟨areaIndex (3,5,8),true,(129819/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 475, 461],⟨areaIndex (0,1,3),true,(15773/40000)⟩⟩,
   .regular ⟨.polynomial 23,[475, 471, 1],⟨areaIndex (0,3,5),true,(315819/1000000)⟩⟩, .regular ⟨.polynomial 24,[473, 471, 5],⟨areaIndex (0,4,7),true,(30507/100000)⟩⟩,
   .regular ⟨.polynomial 30,[486, 68, 483, 470, 12],⟨areaIndex (1,2,5),true,(2727/25000)⟩⟩, .regular ⟨.polynomial 44,[1, 10, 439, 3, 14, 465, 12],⟨areaIndex (0,7,9),true,(155077/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[472, 17, 70, 7, 1, 444, 409],⟨areaIndex (1,7,9),true,(117841/1000000)⟩⟩, .regular ⟨.polynomial 40,[450, 0, 465, 445, 71, 441, 14],⟨areaIndex (5,7,9),true,(73753/500000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 446, 0],⟨areaIndex (3,5,9),true,(380321/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(380321/1000000)⟩, ⟨areaIndex (5,7,9),true,(73753/500000)⟩, ⟨areaIndex (1,7,9),true,(117841/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(155077/1000000)⟩, ⟨areaIndex (1,2,5),true,(2727/25000)⟩, ⟨areaIndex (0,4,7),true,(30507/100000)⟩,
   ⟨areaIndex (0,3,5),true,(315819/1000000)⟩, ⟨areaIndex (0,1,3),true,(15773/40000)⟩, ⟨areaIndex (3,5,8),true,(129819/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(315819/1000000)⟩, ⟨areaIndex (0,7,9),true,(155077/1000000)⟩, ⟨areaIndex (3,5,9),true,(380321/1000000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmpStage1
