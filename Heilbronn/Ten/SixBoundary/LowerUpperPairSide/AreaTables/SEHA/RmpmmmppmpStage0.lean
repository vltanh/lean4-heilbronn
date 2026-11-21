module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(133961/200000)), ((21139/200000),(201211/500000)), ((508947/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((61531/250000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((518767/1000000),(881851/1000000)), ((118877/500000),(683183/1000000)), ((21133/200000),(68379/125000)), ((264237/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(253983/500000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(155093423253/250000000000)⟩, ⟨areaIndex (2,5,9),false,(374790385901/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(952667929/1000000000)⟩, ⟨areaIndex (2,3,4),false,(729433461/1000000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,4),false,(117644243673/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(76525748629/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(15137672027/125000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(66581368097/200000000000)⟩, ⟨areaIndex (0,2,3),true,(183656006753/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (155093423253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (374790385901/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (952667929/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (729433461/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (117644243673/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (76525748629/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (15137672027/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (345982549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (66581368097/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (183656006753/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 3 2 5 8 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 3 4 5 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 4 7 2 3 5 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 8 1 2 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 5 9 1 2 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 9 0 2 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,9) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 0 4 1 2 3 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,8,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 5 0 1 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,1,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 0 8 1 2 3 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 5 1 3 4 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,2,4,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .six 0 8 1 3 4 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 5 1 3 4 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 1 4 7 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,5,7) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,5,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,5,8,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[50, 35, 48, 38, 12],⟨areaIndex (1,2,5),true,(107559/1000000)⟩⟩, .regular ⟨.polynomial 1,[36, 29, 35, 30, 8],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 34, 42, 38, 13],⟨areaIndex (3,4,8),true,(24703/250000)⟩⟩, .regular ⟨.polynomial 3,[32, 16, 28, 22, 5],⟨areaIndex (3,5,8),true,(120719/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 19, 28, 24, 4],⟨areaIndex (2,4,9),true,(109449/1000000)⟩⟩, .regular ⟨.polynomial 5,[30, 47, 18, 52, 29, 48, 15],⟨areaIndex (2,8,9),true,(97773/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[23, 33, 20, 35, 21, 34, 10],⟨areaIndex (5,7,9),true,(115779/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 21, 31, 28, 34, 24, 7],⟨areaIndex (2,4,7),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 24, 37, 40, 7, 5, 14],⟨areaIndex (2,4,8),true,(2553/25000)⟩⟩, .regular ⟨.polynomial 9,[47, 2, 37, 39, 43, 33, 9],⟨areaIndex (1,2,7),true,(103421/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 24, 55, 33, 56, 28, 14],⟨areaIndex (0,7,9),true,(62423/500000)⟩⟩, .regular ⟨.polynomial 11,[49, 4, 46, 34, 10, 29, 14],⟨areaIndex (1,7,9),true,(103571/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(103571/1000000)⟩, ⟨areaIndex (0,7,9),true,(62423/500000)⟩, ⟨areaIndex (1,2,7),true,(103421/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(2553/25000)⟩, ⟨areaIndex (2,4,7),true,(4871/40000)⟩, ⟨areaIndex (5,7,9),true,(115779/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(97773/1000000)⟩, ⟨areaIndex (2,4,9),true,(109449/1000000)⟩, ⟨areaIndex (3,5,8),true,(120719/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(24703/250000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,2,5),true,(107559/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 35, 38, 30, 41, 26, 16],⟨areaIndex (5,7,9),true,(13591/100000)⟩⟩, .regular ⟨.polynomial 13,[3, 47, 41],⟨areaIndex (1,2,3),true,(289421/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 2, 32],⟨areaIndex (1,3,9),true,(289571/1000000)⟩⟩, .regular ⟨.polynomial 15,[43, 7, 36],⟨areaIndex (2,3,4),true,(12311/40000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 41, 32],⟨areaIndex (2,4,5),true,(7203/25000)⟩⟩, .regular ⟨.polynomial 17,[42, 11, 30],⟨areaIndex (2,5,9),true,(283773/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 36, 5],⟨areaIndex (3,5,9),true,(129/320)⟩⟩, .regular ⟨.polynomial 19,[41],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (1,2,5),true,(289421/1000000)⟩⟩, .regular ⟨.polynomial 21,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (2,4,5),false,(27689/40000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (2,3,4),false,(17797/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(17797/25000)⟩, ⟨areaIndex (2,4,5),false,(27689/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(289421/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(129/320)⟩,
   ⟨areaIndex (2,5,9),true,(283773/1000000)⟩, ⟨areaIndex (2,4,5),true,(7203/25000)⟩, ⟨areaIndex (2,3,4),true,(12311/40000)⟩,
   ⟨areaIndex (1,3,9),true,(289571/1000000)⟩, ⟨areaIndex (1,2,3),true,(289421/1000000)⟩, ⟨areaIndex (5,7,9),true,(13591/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[33, 42, 13, 68, 74, 10, 61],⟨areaIndex (1,2,7),true,(124153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[32, 53, 59, 0, 4, 3],⟨areaIndex (2,5,7),false,(62513/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[33, 54, 60, 1, 59, 9, 48],⟨areaIndex (4,5,7),true,(18009/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[32, 43, 58, 59, 13, 11, 56],⟨areaIndex (2,3,8),true,(347279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[33, 44, 59, 60, 65, 23, 10],⟨areaIndex (2,8,9),true,(30337/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[34, 45, 60, 61, 63, 50, 27],⟨areaIndex (3,7,8),true,(10411/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[35, 46, 61, 62, 15, 50, 11],⟨areaIndex (3,8,9),true,(148713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[9, 27, 56, 3, 9],⟨areaIndex (3,5,8),false,(466721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 48, 57, 23, 82, 81, 80],⟨areaIndex (0,1,8),true,(29497/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[35, 46, 4, 58, 17, 55, 53],⟨areaIndex (3,4,8),true,(142723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[36, 47, 5, 59, 63, 15],⟨areaIndex (3,5,8),true,(136119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[36, 49, 53, 56, 64, 18, 17],⟨areaIndex (2,5,7),true,(345921/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(345921/1000000)⟩, ⟨areaIndex (3,5,8),true,(136119/1000000)⟩, ⟨areaIndex (3,4,8),true,(142723/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(29497/250000)⟩, ⟨areaIndex (3,5,8),false,(466721/1000000)⟩, ⟨areaIndex (3,8,9),true,(148713/500000)⟩,
   ⟨areaIndex (3,7,8),true,(10411/100000)⟩, ⟨areaIndex (2,8,9),true,(30337/250000)⟩, ⟨areaIndex (2,3,8),true,(347279/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(18009/125000)⟩, ⟨areaIndex (2,5,7),false,(62513/100000)⟩, ⟨areaIndex (1,2,7),true,(124153/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[37, 50, 54, 57, 1, 52, 49],⟨areaIndex (5,7,8),true,(99463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[17, 24, 55, 35, 23, 16, 74],⟨areaIndex (1,2,7),true,(150121/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 1],⟨areaIndex (2,3,5),true,(710423/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 79, 71],⟨areaIndex (0,1,4),true,(75997/250000)⟩⟩,
   .regular ⟨.polynomial 25,[83, 80, 6],⟨areaIndex (0,3,4),true,(328723/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 75, 69],⟨areaIndex (1,2,3),true,(336121/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[67, 13, 55],⟨areaIndex (2,5,9),true,(76837/250000)⟩⟩, .regular ⟨.polynomial 28,[1, 7, 22, 71, 21],⟨areaIndex (1,2,7),true,(157869/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[79, 72, 78, 5, 51],⟨areaIndex (3,5,7),true,(5513/31250)⟩⟩, .regular ⟨.polynomial 29,[24, 10, 80, 70, 23],⟨areaIndex (1,5,8),true,(52789/500000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 9, 71, 1, 20],⟨areaIndex (3,5,8),true,(139279/1000000)⟩⟩, .regular ⟨.polynomial 31,[19, 60, 72, 16, 15],⟨areaIndex (2,8,9),true,(25693/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(25693/200000)⟩, ⟨areaIndex (3,5,8),true,(139279/1000000)⟩, ⟨areaIndex (1,5,8),true,(52789/500000)⟩,
   ⟨areaIndex (3,5,7),true,(5513/31250)⟩, ⟨areaIndex (1,2,7),true,(157869/1000000)⟩, ⟨areaIndex (2,5,9),true,(76837/250000)⟩,
   ⟨areaIndex (1,2,3),true,(336121/1000000)⟩, ⟨areaIndex (0,3,4),true,(328723/1000000)⟩, ⟨areaIndex (0,1,4),true,(75997/250000)⟩,
   ⟨areaIndex (2,3,5),true,(710423/1000000)⟩, ⟨areaIndex (1,2,7),true,(150121/1000000)⟩, ⟨areaIndex (5,7,8),true,(99463/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[6, 89, 9, 8, 27, 7, 54],⟨areaIndex (0,2,4),true,(345757/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 63, 6, 70, 76, 22, 29],⟨areaIndex (2,4,7),true,(137271/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 66, 11, 82, 29, 16, 56],⟨areaIndex (2,4,8),true,(140011/1000000)⟩⟩, .regular ⟨.polynomial 10,[98, 65, 10, 74, 2, 69, 27],⟨areaIndex (0,7,9),true,(136099/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 39, 87, 75, 31, 70, 30],⟨areaIndex (1,7,9),true,(28437/200000)⟩⟩, .regular ⟨.polynomial 12,[75, 76, 36, 71, 14, 67, 29],⟨areaIndex (5,7,9),true,(142599/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 88, 82],⟨areaIndex (1,2,3),true,(343869/1000000)⟩⟩, .regular ⟨.polynomial 33,[87, 9, 71],⟨areaIndex (1,4,5),true,(145789/500000)⟩⟩,
   .regular ⟨.polynomial 15,[84, 6, 77],⟨areaIndex (2,3,4),true,(323271/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 82, 73],⟨areaIndex (2,4,5),true,(326011/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[83, 10, 71],⟨areaIndex (2,5,9),true,(62893/200000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(343869/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(343869/1000000)⟩, ⟨areaIndex (2,5,9),true,(62893/200000)⟩, ⟨areaIndex (2,4,5),true,(326011/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(323271/1000000)⟩, ⟨areaIndex (1,4,5),true,(145789/500000)⟩, ⟨areaIndex (1,2,3),true,(343869/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(142599/1000000)⟩, ⟨areaIndex (1,7,9),true,(28437/200000)⟩, ⟨areaIndex (0,7,9),true,(136099/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(140011/1000000)⟩, ⟨areaIndex (2,4,7),true,(137271/1000000)⟩, ⟨areaIndex (0,2,4),true,(345757/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(676729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[72, 93, 101, 28, 9, 8, 75],⟨areaIndex (7,8,9),true,(10759/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[69, 90, 96, 18, 2, 40],⟨areaIndex (2,5,7),false,(308917/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[70, 91, 97, 19, 7, 5, 85],⟨areaIndex (4,5,7),true,(30167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[69, 80, 18, 96, 9, 7, 25],⟨areaIndex (2,3,8),true,(379051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[70, 81, 19, 97, 21, 15, 29],⟨areaIndex (2,7,8),true,(21079/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[71, 82, 20, 98, 100, 87, 21],⟨areaIndex (3,7,8),true,(104411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[45, 20, 92, 2, 94, 8],⟨areaIndex (2,8,9),true,(35239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[46, 21, 93, 3, 46],⟨areaIndex (3,5,8),false,(434949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 85, 94, 18, 119, 29, 117],⟨areaIndex (0,1,8),true,(24399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 33, 4, 95, 31, 25],⟨areaIndex (3,5,8),true,(140923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[73, 84, 3, 96, 14, 93, 91],⟨areaIndex (3,4,8),true,(72323/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(72323/500000)⟩, ⟨areaIndex (3,5,8),true,(140923/1000000)⟩, ⟨areaIndex (0,1,8),true,(24399/200000)⟩,
   ⟨areaIndex (3,5,8),false,(434949/1000000)⟩, ⟨areaIndex (2,8,9),true,(35239/250000)⟩, ⟨areaIndex (3,7,8),true,(104411/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(21079/125000)⟩, ⟨areaIndex (2,3,8),true,(379051/1000000)⟩, ⟨areaIndex (4,5,7),true,(30167/200000)⟩,
   ⟨areaIndex (2,5,7),false,(308917/500000)⟩, ⟨areaIndex (7,8,9),true,(10759/100000)⟩, ⟨areaIndex (2,4,5),false,(676729/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[73, 86, 90, 93, 33, 14, 13],⟨areaIndex (2,5,7),true,(375553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[74, 87, 91, 94, 2, 89, 86],⟨areaIndex (5,7,8),true,(12523/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[54, 20, 92, 29, 19, 14, 111],⟨areaIndex (1,2,7),true,(168087/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 1],⟨areaIndex (2,3,5),true,(142289/200000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 116, 108],⟨areaIndex (0,1,4),true,(61599/200000)⟩⟩, .regular ⟨.polynomial 26,[2, 111, 105],⟨areaIndex (1,2,3),true,(354087/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[103, 10, 91],⟨areaIndex (2,5,9),true,(81739/250000)⟩⟩, .regular ⟨.polynomial 34,[12, 97, 17],⟨areaIndex (3,8,9),true,(305001/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 7, 20, 108, 58],⟨areaIndex (1,2,7),true,(11367/62500)⟩⟩, .regular ⟨.polynomial 1,[116, 109, 115, 5, 88],⟨areaIndex (3,5,7),true,(176553/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 11, 117, 107, 60],⟨areaIndex (1,5,8),true,(11557/100000)⟩⟩, .regular ⟨.polynomial 30,[7, 9, 108, 1, 20],⟨areaIndex (3,5,8),true,(141939/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(141939/1000000)⟩, ⟨areaIndex (1,5,8),true,(11557/100000)⟩, ⟨areaIndex (3,5,7),true,(176553/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11367/62500)⟩, ⟨areaIndex (3,8,9),true,(305001/1000000)⟩, ⟨areaIndex (2,5,9),true,(81739/250000)⟩,
   ⟨areaIndex (1,2,3),true,(354087/1000000)⟩, ⟨areaIndex (0,1,4),true,(61599/200000)⟩, ⟨areaIndex (2,3,5),true,(142289/200000)⟩,
   ⟨areaIndex (1,2,7),true,(168087/1000000)⟩, ⟨areaIndex (5,7,8),true,(12523/125000)⟩, ⟨areaIndex (2,5,7),true,(375553/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 31,[19, 97, 109, 4, 15],⟨areaIndex (2,8,9),true,(73131/500000)⟩⟩, .regular ⟨.polynomial 7,[9, 99, 6, 106, 112, 21, 65],⟨areaIndex (2,4,7),true,(140507/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 102, 10, 118, 26, 14, 92],⟨areaIndex (2,4,8),true,(150311/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 121, 115],⟨areaIndex (1,2,3),true,(5748/15625)⟩⟩,
   .regular ⟨.polynomial 33,[120, 5, 104],⟨areaIndex (1,4,5),true,(30157/100000)⟩⟩, .regular ⟨.polynomial 15,[117, 3, 110],⟨areaIndex (2,3,4),true,(326507/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 115, 106],⟨areaIndex (2,4,5),true,(336311/1000000)⟩⟩, .regular ⟨.polynomial 17,[116, 6, 104],⟨areaIndex (2,5,9),true,(166131/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(5748/15625)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(673493/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,4),false,(663689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[102, 123, 129, 14, 2, 73],⟨areaIndex (2,5,7),false,(614617/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(614617/1000000)⟩, ⟨areaIndex (2,3,4),false,(663689/1000000)⟩, ⟨areaIndex (2,4,5),false,(673493/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(5748/15625)⟩, ⟨areaIndex (2,5,9),true,(166131/500000)⟩, ⟨areaIndex (2,4,5),true,(336311/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(326507/1000000)⟩, ⟨areaIndex (1,4,5),true,(30157/100000)⟩, ⟨areaIndex (1,2,3),true,(5748/15625)⟩,
   ⟨areaIndex (2,4,8),true,(150311/1000000)⟩, ⟨areaIndex (2,4,7),true,(140507/1000000)⟩, ⟨areaIndex (2,8,9),true,(73131/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[103, 124, 130, 15, 7, 5, 118],⟨areaIndex (4,5,7),true,(76777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[102, 113, 14, 129, 9, 7, 21],⟨areaIndex (2,3,8),true,(192413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[103, 114, 15, 130, 17, 12, 25],⟨areaIndex (2,7,8),true,(2229/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[104, 115, 16, 131, 133, 120, 17],⟨areaIndex (3,7,8),true,(10443/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[78, 18, 27, 128, 12, 7],⟨areaIndex (1,2,7),true,(190041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[79, 17, 126, 3, 128, 9],⟨areaIndex (2,8,9),true,(150509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 118, 127, 15, 152, 25, 150],⟨areaIndex (0,1,8),true,(122687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 29, 4, 128, 27, 21],⟨areaIndex (3,5,8),true,(71341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[106, 117, 2, 129, 14, 126, 124],⟨areaIndex (3,4,8),true,(145047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[106, 119, 123, 126, 29, 14, 13],⟨areaIndex (2,5,7),true,(24357/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[107, 120, 124, 127, 8, 19, 4],⟨areaIndex (2,7,8),true,(23187/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[108, 121, 125, 128, 3, 123, 120],⟨areaIndex (5,7,8),true,(100447/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(100447/1000000)⟩, ⟨areaIndex (2,7,8),true,(23187/125000)⟩, ⟨areaIndex (2,5,7),true,(24357/62500)⟩,
   ⟨areaIndex (3,4,8),true,(145047/1000000)⟩, ⟨areaIndex (3,5,8),true,(71341/500000)⟩, ⟨areaIndex (0,1,8),true,(122687/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(150509/1000000)⟩, ⟨areaIndex (1,2,7),true,(190041/1000000)⟩, ⟨areaIndex (3,7,8),true,(10443/100000)⟩,
   ⟨areaIndex (2,7,8),true,(2229/12500)⟩, ⟨areaIndex (2,3,8),true,(192413/500000)⟩, ⟨areaIndex (4,5,7),true,(76777/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[8, 0],⟨areaIndex (2,3,5),true,(711727/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 149, 141],⟨areaIndex (0,1,4),true,(308687/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 144, 138],⟨areaIndex (1,2,3),true,(376041/1000000)⟩⟩, .regular ⟨.polynomial 27,[136, 9, 124],⟨areaIndex (2,5,9),true,(336509/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 6, 19, 140, 90],⟨areaIndex (1,2,7),true,(99647/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 1, 140, 138, 91],⟨areaIndex (2,8,9),true,(152311/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[149, 142, 148, 5, 121],⟨areaIndex (3,5,7),true,(176591/1000000)⟩⟩, .regular ⟨.polynomial 29,[22, 11, 150, 140, 93],⟨areaIndex (1,5,8),true,(120013/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 8, 141, 1, 20],⟨areaIndex (3,5,8),true,(71519/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 131, 5, 138, 144, 20, 97],⟨areaIndex (2,4,7),true,(141991/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 134, 9, 150, 25, 13, 124],⟨areaIndex (2,4,8),true,(31211/200000)⟩⟩, .regular ⟨.polynomial 12,[141, 142, 28, 137, 10, 133, 24],⟨areaIndex (5,7,9),true,(9993/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(9993/62500)⟩, ⟨areaIndex (2,4,8),true,(31211/200000)⟩, ⟨areaIndex (2,4,7),true,(141991/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(71519/500000)⟩, ⟨areaIndex (1,5,8),true,(120013/1000000)⟩, ⟨areaIndex (3,5,7),true,(176591/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(152311/1000000)⟩, ⟨areaIndex (1,2,7),true,(99647/500000)⟩, ⟨areaIndex (2,5,9),true,(336509/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(376041/1000000)⟩, ⟨areaIndex (0,1,4),true,(308687/1000000)⟩, ⟨areaIndex (2,3,5),true,(711727/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[7, 154, 148],⟨areaIndex (1,2,3),true,(192647/500000)⟩⟩, .regular ⟨.polynomial 33,[153, 5, 137],⟨areaIndex (1,4,5),true,(306013/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[150, 4, 143],⟨areaIndex (2,3,4),true,(327991/1000000)⟩⟩, .regular ⟨.polynomial 16,[4, 148, 139],⟨areaIndex (2,4,5),true,(68411/200000)⟩⟩,
   .regular ⟨.polynomial 17,[149, 10, 137],⟨areaIndex (2,5,9),true,(338311/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(192647/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(672009/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,4),false,(131589/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[135, 156, 162, 15, 2, 106],⟨areaIndex (2,5,7),false,(306141/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[136, 157, 163, 16, 7, 5, 151],⟨areaIndex (4,5,7),true,(154919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[135, 146, 14, 162, 9, 7, 21],⟨areaIndex (2,3,8),true,(15533/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[136, 147, 15, 163, 165, 152, 16],⟨areaIndex (3,7,8),true,(20887/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(20887/200000)⟩, ⟨areaIndex (2,3,8),true,(15533/40000)⟩, ⟨areaIndex (4,5,7),true,(154919/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(306141/500000)⟩, ⟨areaIndex (2,3,4),false,(131589/200000)⟩, ⟨areaIndex (2,4,5),false,(672009/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(192647/500000)⟩, ⟨areaIndex (2,5,9),true,(338311/1000000)⟩, ⟨areaIndex (2,4,5),true,(68411/200000)⟩,
   ⟨areaIndex (2,3,4),true,(327991/1000000)⟩, ⟨areaIndex (1,4,5),true,(306013/1000000)⟩, ⟨areaIndex (1,2,3),true,(192647/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[110, 17, 26, 160, 11, 6],⟨areaIndex (1,2,7),true,(3204/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[111, 16, 158, 2, 160, 8],⟨areaIndex (2,8,9),true,(154381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 150, 159, 15, 184, 24, 182],⟨areaIndex (0,1,8),true,(122849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 27, 28, 160, 26, 20],⟨areaIndex (3,5,8),true,(143583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[138, 149, 2, 161, 13, 158, 156],⟨areaIndex (3,4,8),true,(9077/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[138, 151, 155, 158, 28, 13, 12],⟨areaIndex (2,5,7),true,(7897/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[139, 152, 156, 159, 7, 19, 4],⟨areaIndex (2,7,8),true,(94851/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[140, 153, 157, 160, 3, 155, 152],⟨areaIndex (5,7,8),true,(50291/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 0],⟨areaIndex (2,3,5),true,(711867/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 181, 173],⟨areaIndex (0,1,4),true,(308849/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[185, 181, 6],⟨areaIndex (0,3,5),true,(329583/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 177, 171],⟨areaIndex (1,2,3),true,(24441/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(24441/62500)⟩, ⟨areaIndex (0,3,5),true,(329583/1000000)⟩, ⟨areaIndex (0,1,4),true,(308849/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(711867/1000000)⟩, ⟨areaIndex (5,7,8),true,(50291/500000)⟩, ⟨areaIndex (2,7,8),true,(94851/500000)⟩,
   ⟨areaIndex (2,5,7),true,(7897/20000)⟩, ⟨areaIndex (3,4,8),true,(9077/62500)⟩, ⟨areaIndex (3,5,8),true,(143583/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(122849/1000000)⟩, ⟨areaIndex (2,8,9),true,(154381/1000000)⟩, ⟨areaIndex (1,2,7),true,(3204/15625)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[169, 10, 157],⟨areaIndex (2,5,9),true,(340381/1000000)⟩⟩, .regular ⟨.polynomial 28,[1, 7, 19, 173, 123],⟨areaIndex (1,2,7),true,(209747/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 1, 173, 171, 124],⟨areaIndex (2,8,9),true,(155267/1000000)⟩⟩, .regular ⟨.polynomial 1,[182, 175, 181, 6, 154],⟨areaIndex (3,5,7),true,(176609/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[196, 7, 5, 22, 154],⟨areaIndex (0,2,5),true,(195107/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 13, 184, 174, 127],⟨areaIndex (1,5,8),true,(123137/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 10, 175, 2, 21],⟨areaIndex (3,5,8),true,(71883/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 176, 183, 2, 191, 25, 24],⟨areaIndex (0,1,8),true,(15383/125000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 166, 7, 173, 179, 22, 132],⟨areaIndex (2,4,7),true,(71313/500000)⟩⟩, .regular ⟨.polynomial 8,[9, 169, 12, 185, 27, 16, 159],⟨areaIndex (2,4,8),true,(80051/500000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 34, 189, 177, 28, 172, 132],⟨areaIndex (1,7,9),true,(34117/200000)⟩⟩, .regular ⟨.polynomial 12,[177, 178, 31, 173, 14, 169, 27],⟨areaIndex (5,7,9),true,(40529/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(40529/250000)⟩, ⟨areaIndex (1,7,9),true,(34117/200000)⟩, ⟨areaIndex (2,4,8),true,(80051/500000)⟩,
   ⟨areaIndex (2,4,7),true,(71313/500000)⟩, ⟨areaIndex (0,1,8),true,(15383/125000)⟩, ⟨areaIndex (3,5,8),true,(71883/500000)⟩,
   ⟨areaIndex (1,5,8),true,(123137/1000000)⟩, ⟨areaIndex (0,2,5),true,(195107/1000000)⟩, ⟨areaIndex (3,5,7),true,(176609/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(155267/1000000)⟩, ⟨areaIndex (1,2,7),true,(209747/1000000)⟩, ⟨areaIndex (2,5,9),true,(340381/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 39,[4, 196, 188],⟨areaIndex (0,1,4),true,(38633/125000)⟩⟩, .regular ⟨.polynomial 13,[11, 191, 185],⟨areaIndex (1,2,3),true,(395747/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[192, 3, 176],⟨areaIndex (1,3,9),true,(71317/200000)⟩⟩, .regular ⟨.polynomial 33,[191, 9, 175],⟨areaIndex (1,4,5),true,(309137/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[188, 7, 181],⟨areaIndex (2,3,4),true,(164313/500000)⟩⟩, .regular ⟨.polynomial 16,[7, 186, 177],⟨areaIndex (2,4,5),true,(173051/500000)⟩⟩,
   .regular ⟨.polynomial 17,[187, 15, 175],⟨areaIndex (2,5,9),true,(341267/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(395747/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(335687/500000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,4),false,(326949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[173, 194, 200, 20, 2, 144],⟨areaIndex (2,5,7),false,(305441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[174, 195, 201, 21, 7, 5, 189],⟨areaIndex (4,5,7),true,(3897/25000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(3897/25000)⟩, ⟨areaIndex (2,5,7),false,(305441/500000)⟩, ⟨areaIndex (2,3,4),false,(326949/500000)⟩,
   ⟨areaIndex (2,4,5),false,(335687/500000)⟩, ⟨areaIndex (1,2,5),true,(395747/1000000)⟩, ⟨areaIndex (2,5,9),true,(341267/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(173051/500000)⟩, ⟨areaIndex (2,3,4),true,(164313/500000)⟩, ⟨areaIndex (1,4,5),true,(309137/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(71317/200000)⟩, ⟨areaIndex (1,2,3),true,(395747/1000000)⟩, ⟨areaIndex (0,1,4),true,(38633/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[173, 184, 18, 200, 10, 7, 27],⟨areaIndex (2,3,8),true,(97559/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[174, 185, 19, 201, 203, 190, 21],⟨areaIndex (3,7,8),true,(104437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[148, 22, 32, 198, 12, 6],⟨areaIndex (1,2,7),true,(212861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[149, 20, 196, 2, 198, 8],⟨areaIndex (2,8,9),true,(31273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 32, 33, 197, 31, 24],⟨areaIndex (3,5,8),true,(28819/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[175, 186, 1, 198, 12, 195, 193],⟨areaIndex (3,4,8),true,(14531/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[175, 188, 192, 195, 33, 12, 11],⟨areaIndex (2,5,7),true,(99387/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[176, 189, 193, 196, 6, 21, 3],⟨areaIndex (2,7,8),true,(11999/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[177, 190, 194, 197, 3, 192, 189],⟨areaIndex (5,7,8),true,(100659/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 0],⟨areaIndex (2,3,5),true,(355973/500000)⟩⟩,
   .regular ⟨.polynomial 25,[221, 218, 4],⟨areaIndex (0,3,4),true,(33131/100000)⟩⟩, .regular ⟨.polynomial 36,[222, 218, 6],⟨areaIndex (0,3,5),true,(66019/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(66019/200000)⟩, ⟨areaIndex (0,3,4),true,(33131/100000)⟩, ⟨areaIndex (2,3,5),true,(355973/500000)⟩,
   ⟨areaIndex (5,7,8),true,(100659/1000000)⟩, ⟨areaIndex (2,7,8),true,(11999/62500)⟩, ⟨areaIndex (2,5,7),true,(99387/250000)⟩,
   ⟨areaIndex (3,4,8),true,(14531/100000)⟩, ⟨areaIndex (3,5,8),true,(28819/200000)⟩, ⟨areaIndex (2,8,9),true,(31273/200000)⟩,
   ⟨areaIndex (1,2,7),true,(212861/1000000)⟩, ⟨areaIndex (3,7,8),true,(104437/1000000)⟩, ⟨areaIndex (2,3,8),true,(97559/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[9, 214, 208],⟨areaIndex (1,2,3),true,(398861/1000000)⟩⟩, .regular ⟨.polynomial 27,[206, 9, 194],⟨areaIndex (2,5,9),true,(68473/200000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 7, 18, 210, 160],⟨areaIndex (1,2,7),true,(215403/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 1, 210, 208, 161],⟨areaIndex (2,8,9),true,(78419/500000)⟩⟩,
   .regular ⟨.polynomial 1,[219, 212, 218, 6, 191],⟨areaIndex (3,5,7),true,(8831/50000)⟩⟩, .regular ⟨.polynomial 37,[233, 7, 5, 21, 191],⟨areaIndex (0,2,5),true,(198799/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 13, 221, 211, 164],⟨areaIndex (1,5,8),true,(25003/200000)⟩⟩, .regular ⟨.polynomial 30,[9, 10, 212, 2, 20],⟨areaIndex (3,5,8),true,(721/5000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 227, 10, 36, 24, 231, 194],⟨areaIndex (0,2,8),true,(40779/250000)⟩⟩, .regular ⟨.polynomial 38,[32, 214, 221, 3, 229, 25, 24],⟨areaIndex (0,1,8),true,(125169/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[226, 8, 210, 26, 31, 28, 168],⟨areaIndex (1,4,9),true,(388401/1000000)⟩⟩, .regular ⟨.polynomial 7,[13, 205, 9, 212, 218, 23, 171],⟨areaIndex (2,4,7),true,(142983/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(142983/1000000)⟩, ⟨areaIndex (1,4,9),true,(388401/1000000)⟩, ⟨areaIndex (0,1,8),true,(125169/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(40779/250000)⟩, ⟨areaIndex (3,5,8),true,(721/5000)⟩, ⟨areaIndex (1,5,8),true,(25003/200000)⟩,
   ⟨areaIndex (0,2,5),true,(198799/1000000)⟩, ⟨areaIndex (3,5,7),true,(8831/50000)⟩, ⟨areaIndex (2,8,9),true,(78419/500000)⟩,
   ⟨areaIndex (1,2,7),true,(215403/1000000)⟩, ⟨areaIndex (2,5,9),true,(68473/200000)⟩, ⟨areaIndex (1,2,3),true,(398861/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 8,[11, 208, 14, 224, 28, 18, 198],⟨areaIndex (2,4,8),true,(162407/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 37, 228, 216, 29, 211, 171],⟨areaIndex (1,7,9),true,(174013/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[216, 217, 32, 212, 16, 208, 28],⟨areaIndex (5,7,9),true,(81853/500000)⟩⟩, .regular ⟨.polynomial 39,[5, 235, 227],⟨areaIndex (0,1,4),true,(311169/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 236, 3],⟨areaIndex (0,2,4),true,(418523/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 231, 225],⟨areaIndex (1,2,3),true,(401403/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[232, 4, 216],⟨areaIndex (1,3,9),true,(360013/1000000)⟩⟩, .regular ⟨.polynomial 33,[231, 12, 215],⟨areaIndex (1,4,5),true,(62203/200000)⟩⟩,
   .regular ⟨.polynomial 15,[228, 8, 221],⟨areaIndex (2,3,4),true,(328983/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 226, 217],⟨areaIndex (2,4,5),true,(348407/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[227, 18, 215],⟨areaIndex (2,5,9),true,(171419/500000)⟩⟩, .regular ⟨.polynomial 43,[7],⟨areaIndex (1,3,4),false,(688831/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(688831/1000000)⟩, ⟨areaIndex (2,5,9),true,(171419/500000)⟩, ⟨areaIndex (2,4,5),true,(348407/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(328983/1000000)⟩, ⟨areaIndex (1,4,5),true,(62203/200000)⟩, ⟨areaIndex (1,3,9),true,(360013/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(401403/1000000)⟩, ⟨areaIndex (0,2,4),true,(418523/1000000)⟩, ⟨areaIndex (0,1,4),true,(311169/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(81853/500000)⟩, ⟨areaIndex (1,7,9),true,(174013/1000000)⟩, ⟨areaIndex (2,4,8),true,(162407/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[6],⟨areaIndex (1,2,5),true,(401403/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(671017/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(651593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[214, 235, 241, 24, 11, 10, 28],⟨areaIndex (0,4,7),true,(165903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[215, 236, 242, 25, 3, 186],⟨areaIndex (2,5,7),false,(152531/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[216, 237, 243, 26, 9, 7, 231],⟨areaIndex (4,5,7),true,(156441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[215, 226, 23, 242, 12, 9, 32],⟨areaIndex (2,3,8),true,(4891/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[216, 227, 24, 243, 245, 232, 26],⟨areaIndex (3,7,8),true,(104439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[190, 27, 37, 240, 14, 7],⟨areaIndex (1,2,7),true,(217097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[191, 25, 238, 2, 240, 10],⟨areaIndex (2,8,9),true,(39359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 37, 38, 239, 36, 29],⟨areaIndex (3,5,8),true,(144379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[217, 228, 1, 240, 14, 237, 235],⟨areaIndex (3,4,8),true,(29071/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(29071/200000)⟩, ⟨areaIndex (3,5,8),true,(144379/1000000)⟩, ⟨areaIndex (2,8,9),true,(39359/250000)⟩,
   ⟨areaIndex (1,2,7),true,(217097/1000000)⟩, ⟨areaIndex (3,7,8),true,(104439/1000000)⟩, ⟨areaIndex (2,3,8),true,(4891/12500)⟩,
   ⟨areaIndex (4,5,7),true,(156441/1000000)⟩, ⟨areaIndex (2,5,7),false,(152531/250000)⟩, ⟨areaIndex (0,4,7),true,(165903/500000)⟩,
   ⟨areaIndex (2,3,4),false,(651593/1000000)⟩, ⟨areaIndex (2,4,5),false,(671017/1000000)⟩, ⟨areaIndex (1,2,5),true,(401403/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[217, 230, 234, 237, 38, 14, 13],⟨areaIndex (2,5,7),true,(79801/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[218, 231, 235, 238, 6, 24, 3],⟨areaIndex (2,7,8),true,(48309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[219, 232, 236, 239, 3, 234, 231],⟨areaIndex (5,7,8),true,(50351/500000)⟩⟩, .regular ⟨.polynomial 23,[7, 0],⟨areaIndex (2,3,5),true,(711991/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[263, 260, 4],⟨areaIndex (0,3,4),true,(66271/200000)⟩⟩, .regular ⟨.polynomial 36,[264, 260, 6],⟨areaIndex (0,3,5),true,(330379/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 256, 250],⟨areaIndex (1,2,3),true,(403097/1000000)⟩⟩, .regular ⟨.polynomial 27,[248, 9, 236],⟨areaIndex (2,5,9),true,(85859/250000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 7, 19, 252, 202],⟨areaIndex (1,2,7),true,(218487/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 1, 252, 250, 203],⟨areaIndex (2,8,9),true,(78847/500000)⟩⟩,
   .regular ⟨.polynomial 1,[261, 254, 260, 6, 233],⟨areaIndex (3,5,7),true,(88313/500000)⟩⟩, .regular ⟨.polynomial 37,[275, 7, 5, 22, 233],⟨areaIndex (0,2,5),true,(50201/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(50201/250000)⟩, ⟨areaIndex (3,5,7),true,(88313/500000)⟩, ⟨areaIndex (2,8,9),true,(78847/500000)⟩,
   ⟨areaIndex (1,2,7),true,(218487/1000000)⟩, ⟨areaIndex (2,5,9),true,(85859/250000)⟩, ⟨areaIndex (1,2,3),true,(403097/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(330379/1000000)⟩, ⟨areaIndex (0,3,4),true,(66271/200000)⟩, ⟨areaIndex (2,3,5),true,(711991/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(50351/500000)⟩, ⟨areaIndex (2,7,8),true,(48309/250000)⟩, ⟨areaIndex (2,5,7),true,(79801/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 29,[23, 13, 263, 253, 206],⟨areaIndex (1,5,8),true,(126039/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 10, 254, 2, 20],⟨areaIndex (3,5,8),true,(72219/500000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 269, 10, 40, 25, 273, 236],⟨areaIndex (0,2,8),true,(33113/200000)⟩⟩, .regular ⟨.polynomial 44,[251, 41, 40, 274, 32, 271, 27],⟨areaIndex (0,8,9),true,(75871/500000)⟩⟩,
   .regular ⟨.polynomial 38,[36, 257, 264, 4, 272, 27, 26],⟨areaIndex (0,1,8),true,(126589/1000000)⟩⟩, .regular ⟨.polynomial 41,[269, 9, 253, 28, 34, 31, 211],⟨areaIndex (1,4,9),true,(392773/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 248, 10, 255, 261, 24, 214],⟨areaIndex (2,4,7),true,(143181/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 251, 15, 267, 30, 19, 241],⟨areaIndex (2,4,8),true,(163657/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 41, 271, 259, 31, 254, 214],⟨areaIndex (1,7,9),true,(22007/125000)⟩⟩, .regular ⟨.polynomial 12,[259, 260, 35, 255, 17, 251, 30],⟨areaIndex (5,7,9),true,(164621/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 278, 270],⟨areaIndex (0,1,4),true,(312589/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 279, 3],⟨areaIndex (0,2,4),true,(211111/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(211111/500000)⟩, ⟨areaIndex (0,1,4),true,(312589/1000000)⟩, ⟨areaIndex (5,7,9),true,(164621/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(22007/125000)⟩, ⟨areaIndex (2,4,8),true,(163657/1000000)⟩, ⟨areaIndex (2,4,7),true,(143181/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(392773/1000000)⟩, ⟨areaIndex (0,1,8),true,(126589/1000000)⟩, ⟨areaIndex (0,8,9),true,(75871/500000)⟩,
   ⟨areaIndex (0,2,8),true,(33113/200000)⟩, ⟨areaIndex (3,5,8),true,(72219/500000)⟩, ⟨areaIndex (1,5,8),true,(126039/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 13,[15, 274, 268],⟨areaIndex (1,2,3),true,(404487/1000000)⟩⟩, .regular ⟨.polynomial 14,[275, 4, 259],⟨areaIndex (1,3,9),true,(45257/125000)⟩⟩,
   .regular ⟨.polynomial 33,[274, 13, 258],⟨areaIndex (1,4,5),true,(312039/1000000)⟩⟩, .regular ⟨.polynomial 15,[271, 8, 264],⟨areaIndex (2,3,4),true,(329181/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 269, 260],⟨areaIndex (2,4,5),true,(349657/1000000)⟩⟩, .regular ⟨.polynomial 17,[270, 19, 258],⟨areaIndex (2,5,9),true,(171847/500000)⟩⟩,
   .regular ⟨.polynomial 43,[7],⟨areaIndex (1,3,4),false,(687411/1000000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (1,2,5),true,(404487/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(670819/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(650343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[258, 263, 18, 289, 42, 40, 264],⟨areaIndex (4,7,8),true,(129171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[258, 279, 285, 26, 12, 11, 30],⟨areaIndex (0,4,7),true,(83297/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(83297/250000)⟩, ⟨areaIndex (4,7,8),true,(129171/1000000)⟩, ⟨areaIndex (2,3,4),false,(650343/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(670819/1000000)⟩, ⟨areaIndex (1,2,5),true,(404487/1000000)⟩, ⟨areaIndex (1,3,4),false,(687411/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(171847/500000)⟩, ⟨areaIndex (2,4,5),true,(349657/1000000)⟩, ⟨areaIndex (2,3,4),true,(329181/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(312039/1000000)⟩, ⟨areaIndex (1,3,9),true,(45257/125000)⟩, ⟨areaIndex (1,2,3),true,(404487/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[259, 280, 286, 27, 4, 230],⟨areaIndex (2,5,7),false,(60971/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[260, 281, 287, 28, 10, 8, 275],⟨areaIndex (4,5,7),true,(78373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[259, 270, 25, 286, 13, 10, 34],⟨areaIndex (2,3,8),true,(97963/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[260, 271, 26, 287, 289, 276, 28],⟨areaIndex (3,7,8),true,(2611/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[234, 29, 39, 284, 15, 8],⟨areaIndex (1,2,7),true,(43883/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[235, 27, 282, 2, 284, 11],⟨areaIndex (2,8,9),true,(79011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 39, 40, 283, 38, 31],⟨areaIndex (3,5,8),true,(18067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[261, 272, 1, 284, 15, 281, 279],⟨areaIndex (3,4,8),true,(145379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[261, 274, 278, 281, 40, 15, 14],⟨areaIndex (2,5,7),true,(399799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[262, 275, 279, 282, 6, 25, 3],⟨areaIndex (2,7,8),true,(606/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[263, 276, 280, 283, 3, 278, 275],⟨areaIndex (5,7,8),true,(4029/40000)⟩⟩, .regular ⟨.polynomial 23,[7, 0],⟨areaIndex (2,3,5),true,(142403/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(142403/200000)⟩, ⟨areaIndex (5,7,8),true,(4029/40000)⟩, ⟨areaIndex (2,7,8),true,(606/3125)⟩,
   ⟨areaIndex (2,5,7),true,(399799/1000000)⟩, ⟨areaIndex (3,4,8),true,(145379/1000000)⟩, ⟨areaIndex (3,5,8),true,(18067/125000)⟩,
   ⟨areaIndex (2,8,9),true,(79011/500000)⟩, ⟨areaIndex (1,2,7),true,(43883/200000)⟩, ⟨areaIndex (3,7,8),true,(2611/25000)⟩,
   ⟨areaIndex (2,3,8),true,(97963/250000)⟩, ⟨areaIndex (4,5,7),true,(78373/500000)⟩, ⟨areaIndex (2,5,7),false,(60971/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[307, 303, 5],⟨areaIndex (0,3,5),true,(41317/125000)⟩⟩, .regular ⟨.polynomial 26,[8, 299, 293],⟨areaIndex (1,2,3),true,(81083/200000)⟩⟩,
   .regular ⟨.polynomial 27,[291, 8, 279],⟨areaIndex (2,5,9),true,(172011/500000)⟩⟩, .regular ⟨.polynomial 28,[1, 6, 19, 295, 245],⟨areaIndex (1,2,7),true,(110089/500000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 1, 295, 293, 246],⟨areaIndex (2,8,9),true,(158163/1000000)⟩⟩, .regular ⟨.polynomial 1,[304, 297, 303, 5, 276],⟨areaIndex (3,5,7),true,(176629/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[318, 6, 5, 22, 276],⟨areaIndex (0,2,5),true,(201899/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 12, 306, 296, 249],⟨areaIndex (1,5,8),true,(633/5000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 9, 297, 2, 19],⟨areaIndex (3,5,8),true,(144567/1000000)⟩⟩, .regular ⟨.polynomial 44,[293, 40, 39, 316, 31, 313, 26],⟨areaIndex (0,8,9),true,(153499/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[35, 299, 306, 3, 314, 26, 25],⟨areaIndex (0,1,8),true,(127403/1000000)⟩⟩, .regular ⟨.polynomial 45,[311, 14, 296, 27, 309, 30, 253],⟨areaIndex (1,4,7),true,(229833/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(229833/1000000)⟩, ⟨areaIndex (0,1,8),true,(127403/1000000)⟩, ⟨areaIndex (0,8,9),true,(153499/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(144567/1000000)⟩, ⟨areaIndex (1,5,8),true,(633/5000)⟩, ⟨areaIndex (0,2,5),true,(201899/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(176629/1000000)⟩, ⟨areaIndex (2,8,9),true,(158163/1000000)⟩, ⟨areaIndex (1,2,7),true,(110089/500000)⟩,
   ⟨areaIndex (2,5,9),true,(172011/500000)⟩, ⟨areaIndex (1,2,3),true,(81083/200000)⟩, ⟨areaIndex (0,3,5),true,(41317/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[0, 301, 25, 28, 308, 15, 27],⟨areaIndex (1,7,8),true,(20647/125000)⟩⟩, .regular ⟨.polynomial 7,[13, 291, 10, 298, 304, 23, 257],⟨areaIndex (2,4,7),true,(143289/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 294, 14, 310, 30, 18, 284],⟨areaIndex (2,4,8),true,(8217/50000)⟩⟩, .regular ⟨.polynomial 11,[13, 41, 314, 302, 31, 297, 257],⟨areaIndex (1,7,9),true,(443/2500)⟩⟩,
   .regular ⟨.polynomial 12,[302, 303, 35, 298, 16, 294, 30],⟨areaIndex (5,7,9),true,(165119/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 321, 313],⟨areaIndex (0,1,4),true,(313403/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 316, 310],⟨areaIndex (1,2,3),true,(203089/500000)⟩⟩, .regular ⟨.polynomial 14,[317, 3, 301],⟨areaIndex (1,3,9),true,(227/625)⟩⟩,
   .regular ⟨.polynomial 33,[316, 12, 300],⟨areaIndex (1,4,5),true,(1563/5000)⟩⟩, .regular ⟨.polynomial 47,[13, 8, 22],⟨areaIndex (1,5,7),true,(392501/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[314, 8, 307],⟨areaIndex (2,3,4),true,(329289/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 312, 303],⟨areaIndex (2,4,5),true,(17517/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(17517/50000)⟩, ⟨areaIndex (2,3,4),true,(329289/1000000)⟩, ⟨areaIndex (1,5,7),true,(392501/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(1563/5000)⟩, ⟨areaIndex (1,3,9),true,(227/625)⟩, ⟨areaIndex (1,2,3),true,(203089/500000)⟩,
   ⟨areaIndex (0,1,4),true,(313403/1000000)⟩, ⟨areaIndex (5,7,9),true,(165119/1000000)⟩, ⟨areaIndex (1,7,9),true,(443/2500)⟩,
   ⟨areaIndex (2,4,8),true,(8217/50000)⟩, ⟨areaIndex (2,4,7),true,(143289/1000000)⟩, ⟨areaIndex (1,7,8),true,(20647/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[313, 19, 301],⟨areaIndex (2,5,9),true,(344163/1000000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (1,2,5),true,(203089/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(670711/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,4),false,(32483/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[300, 305, 18, 331, 40, 38, 306],⟨areaIndex (4,7,8),true,(129497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[300, 321, 327, 25, 3, 271],⟨areaIndex (2,5,7),false,(152371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[301, 322, 328, 26, 9, 6, 316],⟨areaIndex (4,5,7),true,(9807/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[300, 311, 23, 327, 12, 8, 31],⟨areaIndex (2,3,8),true,(78433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[274, 26, 35, 324, 13, 6],⟨areaIndex (1,2,7),true,(13793/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[275, 24, 322, 1, 324, 8],⟨areaIndex (2,8,9),true,(158343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 35, 36, 323, 8, 12],⟨areaIndex (1,5,8),true,(127017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 36, 37, 324, 35, 29],⟨areaIndex (3,5,8),true,(144621/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(144621/1000000)⟩, ⟨areaIndex (1,5,8),true,(127017/1000000)⟩, ⟨areaIndex (2,8,9),true,(158343/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(13793/62500)⟩, ⟨areaIndex (2,3,8),true,(78433/200000)⟩, ⟨areaIndex (4,5,7),true,(9807/62500)⟩,
   ⟨areaIndex (2,5,7),false,(152371/250000)⟩, ⟨areaIndex (4,7,8),true,(129497/1000000)⟩, ⟨areaIndex (2,3,4),false,(32483/50000)⟩,
   ⟨areaIndex (2,4,5),false,(670711/1000000)⟩, ⟨areaIndex (1,2,5),true,(203089/500000)⟩, ⟨areaIndex (2,5,9),true,(344163/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[302, 313, 2, 325, 13, 322, 320],⟨areaIndex (3,4,8),true,(145393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[302, 315, 319, 322, 37, 13, 12],⟨areaIndex (2,5,7),true,(400233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[303, 316, 320, 323, 6, 23, 4],⟨areaIndex (2,7,8),true,(97147/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[304, 317, 321, 324, 3, 319, 316],⟨areaIndex (5,7,8),true,(50369/500000)⟩⟩,
   .regular ⟨.polynomial 23,[48, 0],⟨areaIndex (2,3,5),true,(178007/250000)⟩⟩, .regular ⟨.polynomial 36,[348, 344, 5],⟨areaIndex (0,3,5),true,(330621/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 340, 334],⟨areaIndex (1,2,3),true,(12709/31250)⟩⟩, .regular ⟨.polynomial 48,[8, 30, 3],⟨areaIndex (1,5,7),true,(392931/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[333, 10, 321],⟨areaIndex (2,5,9),true,(344343/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 7, 19, 337, 287],⟨areaIndex (1,2,7),true,(221107/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 1, 337, 335, 288],⟨areaIndex (2,8,9),true,(158421/1000000)⟩⟩, .regular ⟨.polynomial 1,[346, 339, 345, 6, 318],⟨areaIndex (3,5,7),true,(176631/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(176631/1000000)⟩, ⟨areaIndex (2,8,9),true,(158421/1000000)⟩, ⟨areaIndex (1,2,7),true,(221107/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(344343/1000000)⟩, ⟨areaIndex (1,5,7),true,(392931/1000000)⟩, ⟨areaIndex (1,2,3),true,(12709/31250)⟩,
   ⟨areaIndex (0,3,5),true,(330621/1000000)⟩, ⟨areaIndex (2,3,5),true,(178007/250000)⟩, ⟨areaIndex (5,7,8),true,(50369/500000)⟩,
   ⟨areaIndex (2,7,8),true,(97147/500000)⟩, ⟨areaIndex (2,5,7),true,(400233/1000000)⟩, ⟨areaIndex (3,4,8),true,(145393/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 37,[360, 7, 6, 22, 318],⟨areaIndex (0,2,5),true,(81/400)⟩⟩, .regular ⟨.polynomial 49,[23, 9, 5, 338, 19],⟨areaIndex (1,5,8),true,(127091/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 10, 339, 2, 20],⟨areaIndex (3,5,8),true,(72319/500000)⟩⟩, .regular ⟨.polynomial 40,[8, 354, 10, 40, 25, 358, 321],⟨areaIndex (0,2,8),true,(83981/500000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 341, 348, 3, 356, 26, 25],⟨areaIndex (0,1,8),true,(63927/500000)⟩⟩, .regular ⟨.polynomial 45,[353, 15, 338, 27, 351, 29, 295],⟨areaIndex (1,4,7),true,(115121/500000)⟩⟩,
   .regular ⟨.polynomial 41,[354, 9, 338, 28, 34, 30, 296],⟨areaIndex (1,4,9),true,(198293/500000)⟩⟩, .regular ⟨.polynomial 46,[1, 344, 26, 29, 351, 17, 28],⟨areaIndex (1,7,8),true,(165843/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 334, 11, 341, 347, 25, 300],⟨areaIndex (2,4,7),true,(143349/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 337, 16, 353, 31, 20, 327],⟨areaIndex (2,4,8),true,(32943/200000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 41, 357, 345, 32, 340, 300],⟨areaIndex (1,7,9),true,(44457/250000)⟩⟩, .regular ⟨.polynomial 12,[345, 346, 35, 341, 18, 337, 31],⟨areaIndex (5,7,9),true,(165393/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(165393/1000000)⟩, ⟨areaIndex (1,7,9),true,(44457/250000)⟩, ⟨areaIndex (2,4,8),true,(32943/200000)⟩,
   ⟨areaIndex (2,4,7),true,(143349/1000000)⟩, ⟨areaIndex (1,7,8),true,(165843/1000000)⟩, ⟨areaIndex (1,4,9),true,(198293/500000)⟩,
   ⟨areaIndex (1,4,7),true,(115121/500000)⟩, ⟨areaIndex (0,1,8),true,(63927/500000)⟩, ⟨areaIndex (0,2,8),true,(83981/500000)⟩,
   ⟨areaIndex (3,5,8),true,(72319/500000)⟩, ⟨areaIndex (1,5,8),true,(127091/1000000)⟩, ⟨areaIndex (0,2,5),true,(81/400)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 39,[7, 364, 356],⟨areaIndex (0,1,4),true,(156927/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 359, 353],⟨areaIndex (1,2,3),true,(407107/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[360, 3, 344],⟨areaIndex (1,3,9),true,(90957/250000)⟩⟩, .regular ⟨.polynomial 33,[359, 13, 343],⟨areaIndex (1,4,5),true,(313091/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 8, 24],⟨areaIndex (1,5,7),true,(49209/125000)⟩⟩, .regular ⟨.polynomial 15,[357, 8, 350],⟨areaIndex (2,3,4),true,(329349/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 355, 346],⟨areaIndex (2,4,5),true,(70143/200000)⟩⟩, .regular ⟨.polynomial 17,[356, 20, 344],⟨areaIndex (2,5,9),true,(344421/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7],⟨areaIndex (1,3,4),false,(343073/500000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (1,2,5),true,(407107/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(670651/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(129857/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(129857/200000)⟩, ⟨areaIndex (2,4,5),false,(670651/1000000)⟩, ⟨areaIndex (1,2,5),true,(407107/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(343073/500000)⟩, ⟨areaIndex (2,5,9),true,(344421/1000000)⟩, ⟨areaIndex (2,4,5),true,(70143/200000)⟩,
   ⟨areaIndex (2,3,4),true,(329349/1000000)⟩, ⟨areaIndex (1,5,7),true,(49209/125000)⟩, ⟨areaIndex (1,4,5),true,(313091/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(90957/250000)⟩, ⟨areaIndex (1,2,3),true,(407107/1000000)⟩, ⟨areaIndex (0,1,4),true,(156927/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[343, 364, 370, 26, 19, 20, 379],⟨areaIndex (0,7,8),true,(21543/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[344, 365, 371, 27, 3, 315],⟨areaIndex (2,5,7),false,(609359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[345, 366, 372, 28, 10, 7, 360],⟨areaIndex (4,5,7),true,(39257/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[344, 355, 25, 371, 13, 9, 34],⟨areaIndex (2,3,8),true,(392337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[318, 28, 38, 368, 14, 6],⟨areaIndex (1,2,7),true,(221387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[319, 26, 366, 1, 368, 9],⟨areaIndex (2,8,9),true,(3963/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 38, 39, 367, 8, 13],⟨areaIndex (1,5,8),true,(15923/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 39, 40, 368, 38, 31],⟨areaIndex (3,5,8),true,(36167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[346, 357, 2, 369, 14, 366, 364],⟨areaIndex (3,4,8),true,(727/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[346, 359, 363, 366, 40, 14, 13],⟨areaIndex (2,5,7),true,(50059/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[347, 360, 364, 367, 6, 24, 4],⟨areaIndex (2,7,8),true,(389/2000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[348, 361, 365, 368, 3, 363, 360],⟨areaIndex (5,7,8),true,(20149/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(20149/200000)⟩, ⟨areaIndex (2,7,8),true,(389/2000)⟩, ⟨areaIndex (2,5,7),true,(50059/125000)⟩,
   ⟨areaIndex (3,4,8),true,(727/5000)⟩, ⟨areaIndex (3,5,8),true,(36167/250000)⟩, ⟨areaIndex (1,5,8),true,(15923/125000)⟩,
   ⟨areaIndex (2,8,9),true,(3963/25000)⟩, ⟨areaIndex (1,2,7),true,(221387/1000000)⟩, ⟨areaIndex (2,3,8),true,(392337/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(39257/250000)⟩, ⟨areaIndex (2,5,7),false,(609359/1000000)⟩, ⟨areaIndex (0,7,8),true,(21543/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 23,[92, 0],⟨areaIndex (2,3,5),true,(142407/200000)⟩⟩, .regular ⟨.polynomial 36,[392, 388, 5],⟨areaIndex (0,3,5),true,(82667/250000)⟩⟩,
   .regular ⟨.polynomial 50,[389, 13, 2],⟨areaIndex (0,5,7),true,(15073/50000)⟩⟩, .regular ⟨.polynomial 26,[10, 385, 379],⟨areaIndex (1,2,3),true,(407387/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 32, 4],⟨areaIndex (1,5,7),true,(98493/250000)⟩⟩, .regular ⟨.polynomial 27,[378, 11, 366],⟨areaIndex (2,5,9),true,(8613/25000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 8, 20, 382, 332],⟨areaIndex (1,2,7),true,(110809/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 1, 382, 380, 333],⟨areaIndex (2,8,9),true,(158563/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[391, 384, 390, 7, 363],⟨areaIndex (3,5,7),true,(22079/125000)⟩⟩, .regular ⟨.polynomial 37,[405, 8, 7, 23, 363],⟨areaIndex (0,2,5),true,(20283/100000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 10, 5, 383, 20],⟨areaIndex (1,5,8),true,(63717/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 11, 384, 2, 21],⟨areaIndex (3,5,8),true,(144677/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(144677/1000000)⟩, ⟨areaIndex (1,5,8),true,(63717/500000)⟩, ⟨areaIndex (0,2,5),true,(20283/100000)⟩,
   ⟨areaIndex (3,5,7),true,(22079/125000)⟩, ⟨areaIndex (2,8,9),true,(158563/1000000)⟩, ⟨areaIndex (1,2,7),true,(110809/500000)⟩,
   ⟨areaIndex (2,5,9),true,(8613/25000)⟩, ⟨areaIndex (1,5,7),true,(98493/250000)⟩, ⟨areaIndex (1,2,3),true,(407387/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(15073/50000)⟩, ⟨areaIndex (0,3,5),true,(82667/250000)⟩, ⟨areaIndex (2,3,5),true,(142407/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 44,[380, 43, 41, 403, 33, 400, 27],⟨areaIndex (0,8,9),true,(77527/500000)⟩⟩, .regular ⟨.polynomial 38,[36, 386, 393, 3, 401, 27, 26],⟨areaIndex (0,1,8),true,(128103/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 376, 8, 383, 389, 23, 342],⟨areaIndex (2,4,7),true,(17923/125000)⟩⟩, .regular ⟨.polynomial 8,[11, 379, 14, 395, 29, 18, 369],⟨areaIndex (2,4,8),true,(4123/25000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 40, 399, 387, 30, 382, 342],⟨areaIndex (1,7,9),true,(178173/1000000)⟩⟩, .regular ⟨.polynomial 12,[387, 388, 34, 383, 16, 379, 29],⟨areaIndex (5,7,9),true,(165543/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 406, 398],⟨areaIndex (0,1,4),true,(314103/1000000)⟩⟩, .regular ⟨.polynomial 51,[406, 6, 380],⟨areaIndex (0,5,9),true,(170527/500000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 402, 396],⟨areaIndex (1,2,3),true,(203809/500000)⟩⟩, .regular ⟨.polynomial 14,[403, 4, 387],⟨areaIndex (1,3,9),true,(364173/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[398, 7, 391],⟨areaIndex (2,3,4),true,(41173/125000)⟩⟩, .regular ⟨.polynomial 16,[7, 396, 387],⟨areaIndex (2,4,5),true,(8773/25000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(8773/25000)⟩, ⟨areaIndex (2,3,4),true,(41173/125000)⟩, ⟨areaIndex (1,3,9),true,(364173/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(203809/500000)⟩, ⟨areaIndex (0,5,9),true,(170527/500000)⟩, ⟨areaIndex (0,1,4),true,(314103/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(165543/1000000)⟩, ⟨areaIndex (1,7,9),true,(178173/1000000)⟩, ⟨areaIndex (2,4,8),true,(4123/25000)⟩,
   ⟨areaIndex (2,4,7),true,(17923/125000)⟩, ⟨areaIndex (0,1,8),true,(128103/1000000)⟩, ⟨areaIndex (0,8,9),true,(77527/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 17,[397, 16, 385],⟨areaIndex (2,5,9),true,(344563/1000000)⟩⟩, .regular ⟨.polynomial 18,[16, 391, 7],⟨areaIndex (3,5,9),true,(17407/40000)⟩⟩,
   .regular ⟨.polynomial 43,[7],⟨areaIndex (1,3,4),false,(685897/1000000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (1,2,5),true,(203809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[383, 404, 410, 21, 0, 354],⟨areaIndex (2,5,7),false,(609291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[382, 393, 18, 409, 8, 6, 28],⟨areaIndex (2,3,8),true,(392433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[356, 21, 32, 406, 9, 2],⟨areaIndex (1,2,7),true,(55443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[357, 19, 404, 1, 10, 3],⟨areaIndex (1,2,8),true,(2727/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 32, 33, 405, 31, 23],⟨areaIndex (3,5,8),true,(144693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[382, 395, 399, 402, 32, 9, 8],⟨areaIndex (2,5,7),true,(400603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[383, 396, 400, 403, 1, 398, 395],⟨areaIndex (5,7,8),true,(100749/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(100749/1000000)⟩, ⟨areaIndex (2,5,7),true,(400603/1000000)⟩, ⟨areaIndex (3,5,8),true,(144693/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(2727/12500)⟩, ⟨areaIndex (1,2,7),true,(55443/250000)⟩, ⟨areaIndex (2,3,8),true,(392433/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(609291/1000000)⟩, ⟨areaIndex (1,2,5),true,(203809/500000)⟩, ⟨areaIndex (1,3,4),false,(685897/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(17407/40000)⟩, ⟨areaIndex (2,5,9),true,(344563/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(15073/50000)⟩, ⟨areaIndex (0,5,9),true,(170527/500000)⟩, ⟨areaIndex (1,2,3),true,(203809/500000)⟩,
   ⟨areaIndex (1,2,7),true,(55443/250000)⟩, ⟨areaIndex (1,2,8),true,(2727/12500)⟩, ⟨areaIndex (1,3,4),false,(685897/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(364173/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(400603/1000000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(144693/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(17407/40000)⟩, ⟨areaIndex (5,7,8),true,(100749/1000000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmpStage0
