module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(117919/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(135963/200000)), ((132567/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((103779/200000),(907/1000)), ((88027/500000),(392241/500000)), ((21133/200000),(475559/1000000)), ((196733/500000),(872357/1000000)), ((71/100),(1)), ((119863/1000000),(268999/500000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(173882389537/200000000000)⟩, ⟨areaIndex (0,1,3),false,(155363712217/200000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(26882003583/200000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(76935898153/250000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(7785132797/40000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(16978495831/50000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (119666066931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (173882389537/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (155363712217/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (26882003583/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (76935898153/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (7785132797/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (16978495831/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 1 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 5 7 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 8 1 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 8 1 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 0 5 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 5 0 2 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 5 0 4 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 5 2 4 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 8 0 1 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 0 1 3 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 9 0 2 3 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,1,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (5,7,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-105741/100000),[(1,3,5)]), ((-105741/100000),[(1,5,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((1),[(0,4,5),(4,5,9)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,1,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,2,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,3,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (5,7,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 2 3 5 7 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 7 1 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 8 0 3 5 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 5 9 0 3 4 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 9 0 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,4,5,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,4,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (3,5,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms64 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hs,
   clause64_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 36, 21],⟨areaIndex (1,5,7),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 22, 18],⟨areaIndex (5,7,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 22, 14],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 40, 59, 43, 14],⟨areaIndex (1,2,5),true,(47109/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 33, 43, 35, 10],⟨areaIndex (2,5,9),true,(169/1600)⟩⟩, .regular ⟨.polynomial 5,[45, 24, 42, 34, 7],⟨areaIndex (1,3,9),true,(133709/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[26, 23, 25, 24, 3],⟨areaIndex (3,5,7),true,(58263/500000)⟩⟩, .regular ⟨.polynomial 7,[63, 32, 53, 44, 10],⟨areaIndex (0,3,5),true,(37193/125000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 27, 0, 41, 13],⟨areaIndex (0,5,9),true,(26393/250000)⟩⟩, .regular ⟨.polynomial 9,[5, 28, 46, 4, 11],⟨areaIndex (1,5,9),true,(143661/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 24, 44, 3, 9],⟨areaIndex (3,5,8),true,(46867/500000)⟩⟩, .regular ⟨.polynomial 11,[48, 23, 1, 0, 11],⟨areaIndex (1,5,8),true,(4791/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(4791/50000)⟩, ⟨areaIndex (3,5,8),true,(46867/500000)⟩, ⟨areaIndex (1,5,9),true,(143661/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(26393/250000)⟩, ⟨areaIndex (0,3,5),true,(37193/125000)⟩, ⟨areaIndex (3,5,7),true,(58263/500000)⟩,
   ⟨areaIndex (1,3,9),true,(133709/1000000)⟩, ⟨areaIndex (2,5,9),true,(169/1600)⟩, ⟨areaIndex (1,2,5),true,(47109/500000)⟩,
   ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (5,7,9),false,(628107/1000000)⟩, ⟨areaIndex (1,5,7),false,(804171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 24, 31, 26, 10],⟨areaIndex (3,5,8),true,(120009/1000000)⟩⟩, .regular ⟨.polynomial 13,[52, 32, 3, 42, 17],⟨areaIndex (2,5,9),true,(55333/500000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 63, 33, 72, 8, 65, 24],⟨areaIndex (1,5,9),true,(6511/40000)⟩⟩, .regular ⟨.polynomial 15,[29, 58, 27, 60, 28, 59, 22],⟨areaIndex (7,8,9),true,(52827/500000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 57, 41, 71, 53, 60, 19],⟨areaIndex (0,3,8),true,(152609/1000000)⟩⟩, .regular ⟨.polynomial 17,[36, 72, 2, 0, 11, 58, 22],⟨areaIndex (0,8,9),true,(25707/250000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 12, 31, 75, 9, 54, 23],⟨areaIndex (0,7,9),true,(31551/250000)⟩⟩, .regular ⟨.polynomial 19,[71, 6, 63, 50, 69, 44, 28],⟨areaIndex (2,4,8),true,(129459/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 39, 2, 45, 63, 7, 29],⟨areaIndex (4,8,9),true,(63079/500000)⟩⟩, .regular ⟨.polynomial 21,[36, 52, 47, 46, 49, 14, 21],⟨areaIndex (2,4,7),true,(51607/500000)⟩⟩,
   .regular ⟨.polynomial 22,[79, 38, 59, 66, 78, 45, 31],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 23,[80, 36, 59, 14, 70, 8, 23],⟨areaIndex (0,1,7),true,(126269/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(126269/1000000)⟩, ⟨areaIndex (1,4,8),true,(112639/1000000)⟩, ⟨areaIndex (2,4,7),true,(51607/500000)⟩,
   ⟨areaIndex (4,8,9),true,(63079/500000)⟩, ⟨areaIndex (2,4,8),true,(129459/1000000)⟩, ⟨areaIndex (0,7,9),true,(31551/250000)⟩,
   ⟨areaIndex (0,8,9),true,(25707/250000)⟩, ⟨areaIndex (0,3,8),true,(152609/1000000)⟩, ⟨areaIndex (7,8,9),true,(52827/500000)⟩,
   ⟨areaIndex (1,5,9),true,(6511/40000)⟩, ⟨areaIndex (2,5,9),true,(55333/500000)⟩, ⟨areaIndex (3,5,8),true,(120009/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[77, 37, 54, 15, 71, 10, 24],⟨areaIndex (0,2,7),true,(120317/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 72, 61],⟨areaIndex (0,1,3),true,(312269/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 73, 56],⟨areaIndex (0,2,3),true,(306317/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 68, 14],⟨areaIndex (0,3,5),true,(182809/500000)⟩⟩,
   .regular ⟨.polynomial 28,[75, 9, 45],⟨areaIndex (0,3,9),true,(78051/250000)⟩⟩, .regular ⟨.polynomial 29,[17, 61, 43],⟨areaIndex (1,5,7),true,(14091/50000)⟩⟩,
   .regular ⟨.polynomial 30,[60, 8, 54],⟨areaIndex (2,3,4),true,(144607/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 31, 43],⟨areaIndex (3,8,9),false,(300549/500000)⟩⟩,
   .regular ⟨.polynomial 32,[48, 11, 44],⟨areaIndex (4,5,9),true,(156079/500000)⟩⟩, .regular ⟨.polynomial 33,[47, 45, 17],⟨areaIndex (5,7,9),true,(145827/500000)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (2,5,9),false,(343921/500000)⟩⟩, .regular ⟨.polynomial 35,[57],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (2,5,9),false,(343921/500000)⟩, ⟨areaIndex (5,7,9),true,(145827/500000)⟩,
   ⟨areaIndex (4,5,9),true,(156079/500000)⟩, ⟨areaIndex (3,8,9),false,(300549/500000)⟩, ⟨areaIndex (2,3,4),true,(144607/500000)⟩,
   ⟨areaIndex (1,5,7),true,(14091/50000)⟩, ⟨areaIndex (0,3,9),true,(78051/250000)⟩, ⟨areaIndex (0,3,5),true,(182809/500000)⟩,
   ⟨areaIndex (0,2,3),true,(306317/1000000)⟩, ⟨areaIndex (0,1,3),true,(312269/1000000)⟩, ⟨areaIndex (0,2,7),true,(120317/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[61],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 37 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [74, 0] ⟨areaIndex (1,5,9),true,(35477/200000)⟩,
   .support 38 ⟨areaIndex (0,4,5), areaIndex (4,5,9), areaIndex (0,5,9), (1023/1000)⟩ [84, 2] ⟨areaIndex (0,5,9),true,(115053/1000000)⟩, .support 39 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [74, 7] ⟨areaIndex (1,8,9),true,(14383/125000)⟩,
   .regular ⟨.polynomial 40,[86],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 41,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 42,[11],⟨areaIndex (2,4,5),false,(355393/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[54, 79, 90, 19, 97, 51],⟨areaIndex (0,7,9),false,(587533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[55, 80, 91, 20, 16, 81],⟨areaIndex (3,5,7),true,(15857/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[56, 81, 92, 21, 6, 7, 8],⟨areaIndex (5,7,9),false,(70457/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[54, 63, 27, 93, 92, 71, 13],⟨areaIndex (4,5,7),true,(140869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[54, 63, 88, 91, 21, 85, 84],⟨areaIndex (1,3,8),true,(374133/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(374133/1000000)⟩, ⟨areaIndex (4,5,7),true,(140869/1000000)⟩, ⟨areaIndex (5,7,9),false,(70457/125000)⟩,
   ⟨areaIndex (3,5,7),true,(15857/125000)⟩, ⟨areaIndex (0,7,9),false,(587533/1000000)⟩, ⟨areaIndex (2,4,5),false,(355393/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(14383/125000)⟩,
   ⟨areaIndex (0,5,9),true,(115053/1000000)⟩, ⟨areaIndex (1,5,9),true,(35477/200000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[55, 64, 89, 92, 95, 72, 3],⟨areaIndex (3,7,8),true,(49131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[56, 65, 90, 93, 20, 71, 68],⟨areaIndex (3,8,9),true,(69733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[55, 5, 20, 86, 89, 79, 36],⟨areaIndex (2,7,9),true,(94659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 67, 78, 31, 0, 66, 17],⟨areaIndex (7,8,9),true,(64699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[53, 67, 69, 76, 4, 29, 12],⟨areaIndex (1,7,8),true,(9757/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[16, 19, 70, 8, 27, 109, 107],⟨areaIndex (0,1,7),true,(43561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[17, 20, 71, 9, 27, 13, 103],⟨areaIndex (0,2,7),true,(38803/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[18, 67, 5, 42, 18],⟨areaIndex (3,8,9),false,(35883/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[0, 4, 73, 7, 43, 75],⟨areaIndex (3,5,7),true,(138217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[11, 5, 69, 71, 82, 81, 79],⟨areaIndex (3,4,8),true,(15461/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[12, 6, 70, 72, 1, 77],⟨areaIndex (3,5,8),true,(137311/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 73],⟨areaIndex (1,3,5),true,(10908/15625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(10908/15625)⟩, ⟨areaIndex (3,5,8),true,(137311/1000000)⟩, ⟨areaIndex (3,4,8),true,(15461/125000)⟩,
   ⟨areaIndex (3,5,7),true,(138217/1000000)⟩, ⟨areaIndex (3,8,9),false,(35883/62500)⟩, ⟨areaIndex (0,2,7),true,(38803/200000)⟩,
   ⟨areaIndex (0,1,7),true,(43561/250000)⟩, ⟨areaIndex (1,7,8),true,(9757/62500)⟩, ⟨areaIndex (7,8,9),true,(64699/500000)⟩,
   ⟨areaIndex (2,7,9),true,(94659/1000000)⟩, ⟨areaIndex (3,8,9),true,(69733/200000)⟩, ⟨areaIndex (3,7,8),true,(49131/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 44,[11, 74],⟨areaIndex (2,3,5),true,(10908/15625)⟩⟩, .regular ⟨.polynomial 45,[12, 75],⟨areaIndex (3,5,9),true,(10908/15625)⟩⟩,
   .regular ⟨.polynomial 46,[8, 109, 98],⟨areaIndex (0,1,3),true,(90061/250000)⟩⟩, .regular ⟨.polynomial 47,[8, 110, 93],⟨areaIndex (0,2,3),true,(76003/200000)⟩⟩,
   .regular ⟨.polynomial 48,[47, 105, 5],⟨areaIndex (0,3,5),true,(9573/25000)⟩⟩, .regular ⟨.polynomial 1,[28, 8, 82],⟨areaIndex (5,7,9),false,(6949/12500)⟩⟩,
   .regular ⟨.polynomial 2,[29, 7, 78],⟨areaIndex (3,8,9),false,(278413/500000)⟩⟩, .regular ⟨.polynomial 49,[81, 79, 15],⟨areaIndex (5,7,9),true,(157699/500000)⟩⟩,
   .regular ⟨.polynomial 50,[126, 7, 27, 108, 78],⟨areaIndex (1,2,5),true,(2613/25000)⟩⟩, .regular ⟨.polynomial 4,[0, 98, 108, 8, 34],⟨areaIndex (1,2,3),true,(2713/25000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 8, 5, 99, 28],⟨areaIndex (0,3,9),true,(165879/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 9, 11, 100, 29],⟨areaIndex (1,3,9),true,(38777/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(38777/250000)⟩, ⟨areaIndex (0,3,9),true,(165879/500000)⟩, ⟨areaIndex (1,2,3),true,(2713/25000)⟩,
   ⟨areaIndex (1,2,5),true,(2613/25000)⟩, ⟨areaIndex (5,7,9),true,(157699/500000)⟩, ⟨areaIndex (3,8,9),false,(278413/500000)⟩,
   ⟨areaIndex (5,7,9),false,(6949/12500)⟩, ⟨areaIndex (0,3,5),true,(9573/25000)⟩, ⟨areaIndex (0,2,3),true,(76003/200000)⟩,
   ⟨areaIndex (0,1,3),true,(90061/250000)⟩, ⟨areaIndex (3,5,9),true,(10908/15625)⟩, ⟨areaIndex (2,3,5),true,(10908/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[13, 89, 10, 23, 5],⟨areaIndex (3,5,7),true,(146127/1000000)⟩⟩, .regular ⟨.polynomial 52,[32, 11, 8, 59, 31],⟨areaIndex (0,5,9),true,(52293/200000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 86, 36, 15, 37],⟨areaIndex (1,5,8),true,(4537/40000)⟩⟩, .regular ⟨.polynomial 12,[2, 87, 13, 89, 9],⟨areaIndex (3,5,8),true,(8827/62500)⟩⟩,
   .regular ⟨.polynomial 13,[115, 14, 38, 105, 80],⟨areaIndex (2,5,9),true,(7229/62500)⟩⟩, .regular ⟨.polynomial 14,[17, 126, 15, 135, 5, 36, 87],⟨areaIndex (1,5,9),true,(199127/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 127, 10, 14, 95, 37, 41],⟨areaIndex (0,2,7),true,(3164/15625)⟩⟩, .regular ⟨.polynomial 54,[19, 94, 1, 103, 7, 32, 42],⟨areaIndex (1,4,7),true,(133767/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 96, 20, 124, 136, 22, 89],⟨areaIndex (1,4,8),true,(124901/1000000)⟩⟩, .regular ⟨.polynomial 55,[19, 125, 7, 23, 10, 97, 90],⟨areaIndex (4,8,9),true,(29113/200000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 14, 118, 8, 129, 4, 45],⟨areaIndex (0,1,7),true,(39753/200000)⟩⟩, .regular ⟨.polynomial 56,[131, 95, 25, 9, 127, 21, 47],⟨areaIndex (0,3,8),true,(191911/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(191911/1000000)⟩, ⟨areaIndex (0,1,7),true,(39753/200000)⟩, ⟨areaIndex (4,8,9),true,(29113/200000)⟩,
   ⟨areaIndex (1,4,8),true,(124901/1000000)⟩, ⟨areaIndex (1,4,7),true,(133767/1000000)⟩, ⟨areaIndex (0,2,7),true,(3164/15625)⟩,
   ⟨areaIndex (1,5,9),true,(199127/1000000)⟩, ⟨areaIndex (2,5,9),true,(7229/62500)⟩, ⟨areaIndex (3,5,8),true,(8827/62500)⟩,
   ⟨areaIndex (1,5,8),true,(4537/40000)⟩, ⟨areaIndex (0,5,9),true,(52293/200000)⟩, ⟨areaIndex (3,5,7),true,(146127/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[20, 16, 19, 33, 43, 101, 42],⟨areaIndex (0,7,9),true,(50179/250000)⟩⟩, .regular ⟨.polynomial 25,[2, 132, 121],⟨areaIndex (0,1,3),true,(76953/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 133, 116],⟨areaIndex (0,2,3),true,(24281/62500)⟩⟩, .regular ⟨.polynomial 27,[3, 128, 11],⟨areaIndex (0,3,5),true,(426143/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[135, 3, 105],⟨areaIndex (0,3,9),true,(96679/250000)⟩⟩, .regular ⟨.polynomial 58,[8, 14, 105],⟨areaIndex (1,4,5),true,(165663/500000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 37, 104],⟨areaIndex (1,5,7),true,(362537/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 54, 103],⟨areaIndex (3,8,9),false,(110581/200000)⟩⟩,
   .regular ⟨.polynomial 32,[108, 10, 104],⟨areaIndex (4,5,9),true,(66313/200000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(133687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[105, 130, 141, 11, 140, 4, 119],⟨areaIndex (4,5,7),true,(143799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[106, 131, 142, 12, 21, 17, 58],⟨areaIndex (5,7,9),false,(21741/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(21741/40000)⟩, ⟨areaIndex (4,5,7),true,(143799/1000000)⟩, ⟨areaIndex (2,5,9),false,(133687/200000)⟩,
   ⟨areaIndex (4,5,9),true,(66313/200000)⟩, ⟨areaIndex (3,8,9),false,(110581/200000)⟩, ⟨areaIndex (1,5,7),true,(362537/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(165663/500000)⟩, ⟨areaIndex (0,3,9),true,(96679/250000)⟩, ⟨areaIndex (0,3,5),true,(426143/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(24281/62500)⟩, ⟨areaIndex (0,1,3),true,(76953/200000)⟩, ⟨areaIndex (0,7,9),true,(50179/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[103, 112, 137, 140, 13, 16, 5],⟨areaIndex (1,7,8),true,(44857/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[104, 113, 138, 141, 144, 121, 24],⟨areaIndex (3,7,8),true,(101257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[105, 114, 139, 142, 9, 120, 36],⟨areaIndex (3,8,9),true,(180443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[106, 115, 140, 143, 14, 114, 31],⟨areaIndex (7,8,9),true,(14431/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[105, 27, 9, 136, 139, 129, 23],⟨areaIndex (2,7,9),true,(11891/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[64, 33, 118, 28, 15, 157, 155],⟨areaIndex (0,1,7),true,(209907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[65, 34, 119, 29, 15, 61, 151],⟨areaIndex (0,2,7),true,(116689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[66, 115, 4, 27, 15, 29],⟨areaIndex (0,5,8),true,(48631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[12, 4, 121, 6, 28, 42],⟨areaIndex (3,5,7),true,(30321/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[9, 5, 117, 119, 130, 129, 127],⟨areaIndex (3,4,8),true,(4993/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[10, 6, 118, 120, 1, 44],⟨areaIndex (3,5,8),true,(145391/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 121],⟨areaIndex (1,3,5),true,(701107/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(701107/1000000)⟩, ⟨areaIndex (3,5,8),true,(145391/1000000)⟩, ⟨areaIndex (3,4,8),true,(4993/40000)⟩,
   ⟨areaIndex (3,5,7),true,(30321/200000)⟩, ⟨areaIndex (0,5,8),true,(48631/500000)⟩, ⟨areaIndex (0,2,7),true,(116689/500000)⟩,
   ⟨areaIndex (0,1,7),true,(209907/1000000)⟩, ⟨areaIndex (2,7,9),true,(11891/125000)⟩, ⟨areaIndex (7,8,9),true,(14431/100000)⟩,
   ⟨areaIndex (3,8,9),true,(180443/500000)⟩, ⟨areaIndex (3,7,8),true,(101257/1000000)⟩, ⟨areaIndex (1,7,8),true,(44857/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[10, 122],⟨areaIndex (2,3,5),true,(701107/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 123],⟨areaIndex (3,5,9),true,(701107/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 157, 146],⟨areaIndex (0,1,3),true,(395907/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 158, 141],⟨areaIndex (0,2,3),true,(209689/500000)⟩⟩,
   .regular ⟨.polynomial 48,[28, 8, 5],⟨areaIndex (0,3,5),true,(108641/250000)⟩⟩, .regular ⟨.polynomial 1,[76, 8, 130],⟨areaIndex (5,7,9),false,(135633/250000)⟩⟩,
   .regular ⟨.polynomial 2,[77, 7, 126],⟨areaIndex (3,8,9),false,(274373/500000)⟩⟩, .regular ⟨.polynomial 49,[129, 127, 15],⟨areaIndex (5,7,9),true,(33031/100000)⟩⟩,
   .regular ⟨.polynomial 50,[174, 7, 75, 46, 126],⟨areaIndex (1,2,5),true,(109821/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 146, 156, 8, 23],⟨areaIndex (1,2,3),true,(4513/40000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 140, 29, 143, 81],⟨areaIndex (0,3,4),true,(199721/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 9, 11, 148, 77],⟨areaIndex (1,3,9),true,(159101/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(159101/1000000)⟩, ⟨areaIndex (0,3,4),true,(199721/1000000)⟩, ⟨areaIndex (1,2,3),true,(4513/40000)⟩,
   ⟨areaIndex (1,2,5),true,(109821/1000000)⟩, ⟨areaIndex (5,7,9),true,(33031/100000)⟩, ⟨areaIndex (3,8,9),false,(274373/500000)⟩,
   ⟨areaIndex (5,7,9),false,(135633/250000)⟩, ⟨areaIndex (0,3,5),true,(108641/250000)⟩, ⟨areaIndex (0,2,3),true,(209689/500000)⟩,
   ⟨areaIndex (0,1,3),true,(395907/1000000)⟩, ⟨areaIndex (3,5,9),true,(701107/1000000)⟩, ⟨areaIndex (2,3,5),true,(701107/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 6,[13, 137, 10, 22, 5],⟨areaIndex (3,5,7),true,(154011/1000000)⟩⟩, .regular ⟨.polynomial 52,[80, 11, 8, 44, 79],⟨areaIndex (0,5,9),true,(135541/500000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 134, 0, 15, 85],⟨areaIndex (0,5,8),true,(50707/500000)⟩⟩, .regular ⟨.polynomial 11,[15, 135, 45, 16, 86],⟨areaIndex (1,5,8),true,(1869/15625)⟩⟩,
   .regular ⟨.polynomial 12,[3, 136, 14, 138, 10],⟨areaIndex (3,5,8),true,(146583/1000000)⟩⟩, .regular ⟨.polynomial 13,[164, 15, 47, 154, 129],⟨areaIndex (2,5,9),true,(29733/250000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 175, 16, 184, 6, 85, 136],⟨areaIndex (1,5,9),true,(201049/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 142, 0, 151, 7, 32, 90],⟨areaIndex (1,4,7),true,(27131/200000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 144, 20, 172, 184, 22, 137],⟨areaIndex (1,4,8),true,(64553/500000)⟩⟩, .regular ⟨.polynomial 55,[19, 173, 7, 23, 40, 145, 138],⟨areaIndex (4,8,9),true,(153391/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 14, 166, 8, 177, 3, 93],⟨areaIndex (0,1,7),true,(110959/500000)⟩⟩, .regular ⟨.polynomial 56,[12, 143, 25, 9, 175, 21, 95],⟨areaIndex (0,3,8),true,(195653/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(195653/1000000)⟩, ⟨areaIndex (0,1,7),true,(110959/500000)⟩, ⟨areaIndex (4,8,9),true,(153391/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(64553/500000)⟩, ⟨areaIndex (1,4,7),true,(27131/200000)⟩, ⟨areaIndex (1,5,9),true,(201049/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(29733/250000)⟩, ⟨areaIndex (3,5,8),true,(146583/1000000)⟩, ⟨areaIndex (1,5,8),true,(1869/15625)⟩,
   ⟨areaIndex (0,5,8),true,(50707/500000)⟩, ⟨areaIndex (0,5,9),true,(135541/500000)⟩, ⟨areaIndex (3,5,7),true,(154011/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 57,[20, 16, 19, 31, 91, 149, 90],⟨areaIndex (0,7,9),true,(226913/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 180, 169],⟨areaIndex (0,1,3),true,(203959/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 11, 9],⟨areaIndex (0,3,5),true,(8873/20000)⟩⟩, .regular ⟨.polynomial 28,[182, 2, 152],⟨areaIndex (0,3,9),true,(412913/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[180, 13, 152],⟨areaIndex (0,4,5),true,(143707/500000)⟩⟩, .regular ⟨.polynomial 58,[8, 13, 153],⟨areaIndex (1,4,5),true,(170861/500000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 41, 152],⟨areaIndex (1,5,7),true,(98011/250000)⟩⟩, .regular ⟨.polynomial 62,[18, 102, 156],⟨areaIndex (5,7,9),false,(270063/500000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 103, 152],⟨areaIndex (3,8,9),false,(273777/500000)⟩⟩, .regular ⟨.polynomial 32,[157, 11, 153],⟨areaIndex (4,5,9),true,(339391/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(660609/1000000)⟩⟩, .support 63 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 99] ⟨areaIndex (0,1,9),true,(18893/200000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(18893/200000)⟩, ⟨areaIndex (2,5,9),false,(660609/1000000)⟩, ⟨areaIndex (4,5,9),true,(339391/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(273777/500000)⟩, ⟨areaIndex (5,7,9),false,(270063/500000)⟩, ⟨areaIndex (1,5,7),true,(98011/250000)⟩,
   ⟨areaIndex (1,4,5),true,(170861/500000)⟩, ⟨areaIndex (0,4,5),true,(143707/500000)⟩, ⟨areaIndex (0,3,9),true,(412913/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(8873/20000)⟩, ⟨areaIndex (0,1,3),true,(203959/500000)⟩, ⟨areaIndex (0,7,9),true,(226913/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 64,[26],⟨areaIndex (1,2,5),true,(4513/40000)⟩⟩, .regular ⟨.polynomial 40,[8],⟨areaIndex (0,2,5),true,(143707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[157, 182, 193, 15, 2, 154],⟨areaIndex (0,7,9),false,(293679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[158, 183, 194, 16, 10, 9, 172],⟨areaIndex (4,5,7),true,(146051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[155, 164, 25, 192, 17, 20, 9],⟨areaIndex (1,7,8),true,(94457/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[156, 165, 26, 193, 196, 173, 28],⟨areaIndex (3,7,8),true,(102483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[157, 166, 27, 194, 14, 172, 40],⟨areaIndex (3,8,9),true,(365423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[158, 167, 28, 195, 18, 166, 35],⟨areaIndex (7,8,9),true,(1507/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[157, 31, 13, 188, 191, 181, 26],⟨areaIndex (2,7,9),true,(19087/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[116, 37, 170, 32, 19, 209, 9],⟨areaIndex (0,1,7),true,(225437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[117, 38, 171, 33, 42, 8, 203],⟨areaIndex (0,2,7),true,(252929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[118, 167, 4, 30, 20, 33],⟨areaIndex (0,5,8),true,(51449/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(51449/500000)⟩, ⟨areaIndex (0,2,7),true,(252929/1000000)⟩, ⟨areaIndex (0,1,7),true,(225437/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19087/200000)⟩, ⟨areaIndex (7,8,9),true,(1507/10000)⟩, ⟨areaIndex (3,8,9),true,(365423/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(102483/1000000)⟩, ⟨areaIndex (1,7,8),true,(94457/500000)⟩, ⟨areaIndex (4,5,7),true,(146051/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(293679/500000)⟩, ⟨areaIndex (0,2,5),true,(143707/500000)⟩, ⟨areaIndex (1,2,5),true,(4513/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[15, 4, 173, 6, 31, 46],⟨areaIndex (3,5,7),true,(156119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[17, 5, 169, 171, 182, 181, 179],⟨areaIndex (3,4,8),true,(5001/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[18, 6, 170, 172, 1, 48],⟨areaIndex (3,5,8),true,(73799/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 173],⟨areaIndex (1,3,5),true,(702333/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 174],⟨areaIndex (2,3,5),true,(702333/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 175],⟨areaIndex (3,5,9),true,(702333/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 209, 198],⟨areaIndex (0,1,3),true,(411437/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 210, 193],⟨areaIndex (0,2,3),true,(438929/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[32, 8, 5],⟨areaIndex (0,3,5),true,(446149/1000000)⟩⟩, .regular ⟨.polynomial 1,[128, 8, 182],⟨areaIndex (5,7,9),false,(269009/500000)⟩⟩,
   .regular ⟨.polynomial 2,[129, 7, 178],⟨areaIndex (3,8,9),false,(546539/1000000)⟩⟩, .regular ⟨.polynomial 49,[181, 179, 15],⟨areaIndex (5,7,9),true,(3367/10000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(3367/10000)⟩, ⟨areaIndex (3,8,9),false,(546539/1000000)⟩, ⟨areaIndex (5,7,9),false,(269009/500000)⟩,
   ⟨areaIndex (0,3,5),true,(446149/1000000)⟩, ⟨areaIndex (0,2,3),true,(438929/1000000)⟩, ⟨areaIndex (0,1,3),true,(411437/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(702333/1000000)⟩, ⟨areaIndex (2,3,5),true,(702333/1000000)⟩, ⟨areaIndex (1,3,5),true,(702333/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(73799/500000)⟩, ⟨areaIndex (3,4,8),true,(5001/40000)⟩, ⟨areaIndex (3,5,7),true,(156119/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 4,[23, 197, 207, 7, 25],⟨areaIndex (1,2,3),true,(114757/1000000)⟩⟩, .regular ⟨.polynomial 59,[4, 191, 33, 194, 132],⟨areaIndex (0,3,4),true,(103461/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 8, 10, 199, 128],⟨areaIndex (1,3,9),true,(40219/250000)⟩⟩, .regular ⟨.polynomial 6,[12, 188, 9, 21, 4],⟨areaIndex (3,5,7),true,(156811/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 10, 7, 46, 130],⟨areaIndex (0,5,9),true,(14053/50000)⟩⟩, .regular ⟨.polynomial 60,[8, 185, 0, 14, 136],⟨areaIndex (0,5,8),true,(52707/500000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 186, 47, 15, 137],⟨areaIndex (1,5,8),true,(120679/1000000)⟩⟩, .regular ⟨.polynomial 12,[3, 187, 13, 189, 9],⟨areaIndex (3,5,8),true,(37127/250000)⟩⟩,
   .regular ⟨.polynomial 13,[215, 14, 49, 205, 180],⟨areaIndex (2,5,9),true,(29837/250000)⟩⟩, .regular ⟨.polynomial 14,[17, 226, 15, 235, 6, 31, 187],⟨areaIndex (1,5,9),true,(101719/500000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 193, 0, 202, 7, 30, 141],⟨areaIndex (1,4,7),true,(68433/500000)⟩⟩, .regular ⟨.polynomial 22,[16, 195, 19, 223, 235, 21, 188],⟨areaIndex (1,4,8),true,(130897/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(130897/1000000)⟩, ⟨areaIndex (1,4,7),true,(68433/500000)⟩, ⟨areaIndex (1,5,9),true,(101719/500000)⟩,
   ⟨areaIndex (2,5,9),true,(29837/250000)⟩, ⟨areaIndex (3,5,8),true,(37127/250000)⟩, ⟨areaIndex (1,5,8),true,(120679/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(52707/500000)⟩, ⟨areaIndex (0,5,9),true,(14053/50000)⟩, ⟨areaIndex (3,5,7),true,(156811/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(40219/250000)⟩, ⟨areaIndex (0,3,4),true,(103461/500000)⟩, ⟨areaIndex (1,2,3),true,(114757/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 55,[18, 224, 7, 22, 44, 196, 189],⟨areaIndex (4,8,9),true,(157767/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 13, 217, 8, 228, 3, 144],⟨areaIndex (0,1,7),true,(58309/250000)⟩⟩,
   .regular ⟨.polynomial 56,[12, 194, 24, 9, 226, 20, 146],⟨areaIndex (0,3,8),true,(199123/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 15, 18, 30, 37, 200, 141],⟨areaIndex (0,7,9),true,(47871/200000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 231, 220],⟨areaIndex (0,1,3),true,(104809/250000)⟩⟩, .regular ⟨.polynomial 27,[2, 11, 9],⟨areaIndex (0,3,5),true,(90609/200000)⟩⟩,
   .regular ⟨.polynomial 28,[233, 2, 203],⟨areaIndex (0,3,9),true,(85071/200000)⟩⟩, .regular ⟨.polynomial 61,[231, 13, 203],⟨areaIndex (0,4,5),true,(145707/500000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 13, 204],⟨areaIndex (1,4,5),true,(5384/15625)⟩⟩, .regular ⟨.polynomial 29,[14, 40, 203],⟨areaIndex (1,5,7),true,(402593/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 153, 207],⟨areaIndex (5,7,9),false,(268663/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 154, 203],⟨areaIndex (3,8,9),false,(545629/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(545629/1000000)⟩, ⟨areaIndex (5,7,9),false,(268663/500000)⟩, ⟨areaIndex (1,5,7),true,(402593/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(5384/15625)⟩, ⟨areaIndex (0,4,5),true,(145707/500000)⟩, ⟨areaIndex (0,3,9),true,(85071/200000)⟩,
   ⟨areaIndex (0,3,5),true,(90609/200000)⟩, ⟨areaIndex (0,1,3),true,(104809/250000)⟩, ⟨areaIndex (0,7,9),true,(47871/200000)⟩,
   ⟨areaIndex (0,3,8),true,(199123/1000000)⟩, ⟨areaIndex (0,1,7),true,(58309/250000)⟩, ⟨areaIndex (4,8,9),true,(157767/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[208, 11, 204],⟨areaIndex (4,5,9),true,(343767/1000000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(656233/1000000)⟩⟩,
   .support 63 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 47] ⟨areaIndex (0,1,9),true,(49661/500000)⟩, .regular ⟨.polynomial 64,[26],⟨areaIndex (1,2,5),true,(114757/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8],⟨areaIndex (0,2,5),true,(145707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[208, 233, 244, 15, 9, 8, 222],⟨areaIndex (4,5,7),true,(18359/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[205, 214, 24, 242, 16, 19, 8],⟨areaIndex (1,7,8),true,(193147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[206, 215, 25, 243, 246, 223, 27],⟨areaIndex (3,7,8),true,(51459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[207, 216, 26, 244, 13, 222, 38],⟨areaIndex (3,8,9),true,(91887/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[208, 217, 27, 245, 17, 216, 33],⟨areaIndex (7,8,9),true,(153627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[207, 30, 12, 238, 241, 231, 25],⟨areaIndex (2,7,9),true,(47737/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[166, 35, 220, 31, 18, 259, 8],⟨areaIndex (0,1,7),true,(233807/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(233807/1000000)⟩, ⟨areaIndex (2,7,9),true,(47737/500000)⟩, ⟨areaIndex (7,8,9),true,(153627/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(91887/250000)⟩, ⟨areaIndex (3,7,8),true,(51459/500000)⟩, ⟨areaIndex (1,7,8),true,(193147/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(18359/125000)⟩, ⟨areaIndex (0,2,5),true,(145707/500000)⟩, ⟨areaIndex (1,2,5),true,(114757/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(49661/500000)⟩, ⟨areaIndex (2,5,9),false,(656233/1000000)⟩, ⟨areaIndex (4,5,9),true,(343767/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[167, 36, 221, 32, 40, 7, 253],⟨areaIndex (0,2,7),true,(132207/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[168, 217, 4, 29, 19, 32],⟨areaIndex (0,5,8),true,(53277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[14, 4, 223, 6, 30, 44],⟨areaIndex (3,5,7),true,(39447/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[16, 5, 219, 221, 232, 231, 229],⟨areaIndex (3,4,8),true,(15649/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[17, 6, 220, 222, 1, 46],⟨areaIndex (3,5,8),true,(148869/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 223],⟨areaIndex (1,3,5),true,(43923/62500)⟩⟩,
   .regular ⟨.polynomial 44,[10, 224],⟨areaIndex (2,3,5),true,(43923/62500)⟩⟩, .regular ⟨.polynomial 45,[11, 225],⟨areaIndex (3,5,9),true,(43923/62500)⟩⟩,
   .regular ⟨.polynomial 46,[8, 259, 248],⟨areaIndex (0,1,3),true,(419807/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 260, 243],⟨areaIndex (0,2,3),true,(225207/500000)⟩⟩,
   .regular ⟨.polynomial 48,[31, 8, 5],⟨areaIndex (0,3,5),true,(227273/500000)⟩⟩, .regular ⟨.polynomial 1,[178, 8, 232],⟨areaIndex (5,7,9),false,(536349/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(536349/1000000)⟩, ⟨areaIndex (0,3,5),true,(227273/500000)⟩, ⟨areaIndex (0,2,3),true,(225207/500000)⟩,
   ⟨areaIndex (0,1,3),true,(419807/1000000)⟩, ⟨areaIndex (3,5,9),true,(43923/62500)⟩, ⟨areaIndex (2,3,5),true,(43923/62500)⟩,
   ⟨areaIndex (1,3,5),true,(43923/62500)⟩, ⟨areaIndex (3,5,8),true,(148869/1000000)⟩, ⟨areaIndex (3,4,8),true,(15649/125000)⟩,
   ⟨areaIndex (3,5,7),true,(39447/250000)⟩, ⟨areaIndex (0,5,8),true,(53277/500000)⟩, ⟨areaIndex (0,2,7),true,(132207/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 2,[179, 7, 228],⟨areaIndex (3,8,9),false,(136317/250000)⟩⟩, .regular ⟨.polynomial 49,[231, 229, 15],⟨areaIndex (5,7,9),true,(339627/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[22, 247, 257, 7, 24],⟨areaIndex (1,2,3),true,(115857/1000000)⟩⟩, .regular ⟨.polynomial 59,[4, 241, 32, 244, 182],⟨areaIndex (0,3,4),true,(26421/125000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 8, 10, 249, 178],⟨areaIndex (1,3,9),true,(40457/250000)⟩⟩, .regular ⟨.polynomial 6,[12, 238, 9, 21, 4],⟨areaIndex (3,5,7),true,(39509/250000)⟩⟩,
   .regular ⟨.polynomial 52,[25, 10, 7, 45, 180],⟨areaIndex (0,5,9),true,(285607/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 235, 0, 14, 186],⟨areaIndex (0,5,8),true,(2693/25000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 236, 46, 15, 187],⟨areaIndex (1,5,8),true,(121507/1000000)⟩⟩, .regular ⟨.polynomial 12,[3, 237, 13, 239, 9],⟨areaIndex (3,5,8),true,(74629/500000)⟩⟩,
   .regular ⟨.polynomial 13,[265, 14, 48, 255, 230],⟨areaIndex (2,5,9),true,(119721/1000000)⟩⟩, .regular ⟨.polynomial 14,[17, 276, 15, 285, 6, 30, 237],⟨areaIndex (1,5,9),true,(20459/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(20459/100000)⟩, ⟨areaIndex (2,5,9),true,(119721/1000000)⟩, ⟨areaIndex (3,5,8),true,(74629/500000)⟩,
   ⟨areaIndex (1,5,8),true,(121507/1000000)⟩, ⟨areaIndex (0,5,8),true,(2693/25000)⟩, ⟨areaIndex (0,5,9),true,(285607/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(39509/250000)⟩, ⟨areaIndex (1,3,9),true,(40457/250000)⟩, ⟨areaIndex (0,3,4),true,(26421/125000)⟩,
   ⟨areaIndex (1,2,3),true,(115857/1000000)⟩, ⟨areaIndex (5,7,9),true,(339627/1000000)⟩, ⟨areaIndex (3,8,9),false,(136317/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 54,[18, 243, 0, 252, 7, 30, 191],⟨areaIndex (1,4,7),true,(137399/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 245, 19, 273, 285, 21, 238],⟨areaIndex (1,4,8),true,(26369/200000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 274, 7, 22, 43, 246, 239],⟨areaIndex (4,8,9),true,(39957/250000)⟩⟩, .regular ⟨.polynomial 23,[18, 13, 267, 8, 278, 3, 194],⟨areaIndex (0,1,7),true,(239051/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[12, 244, 24, 9, 276, 20, 196],⟨areaIndex (0,3,8),true,(200903/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 15, 18, 30, 36, 250, 191],⟨areaIndex (0,7,9),true,(49277/200000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 281, 270],⟨areaIndex (0,1,3),true,(425051/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 11, 9],⟨areaIndex (0,3,5),true,(457881/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[283, 2, 253],⟨areaIndex (0,3,9),true,(86477/200000)⟩⟩, .regular ⟨.polynomial 61,[281, 13, 253],⟨areaIndex (0,4,5),true,(7343/25000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 13, 254],⟨areaIndex (1,4,5),true,(21647/62500)⟩⟩, .regular ⟨.polynomial 29,[14, 40, 253],⟨areaIndex (1,5,7),true,(203827/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(203827/500000)⟩, ⟨areaIndex (1,4,5),true,(21647/62500)⟩, ⟨areaIndex (0,4,5),true,(7343/25000)⟩,
   ⟨areaIndex (0,3,9),true,(86477/200000)⟩, ⟨areaIndex (0,3,5),true,(457881/1000000)⟩, ⟨areaIndex (0,1,3),true,(425051/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(49277/200000)⟩, ⟨areaIndex (0,3,8),true,(200903/1000000)⟩, ⟨areaIndex (0,1,7),true,(239051/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(39957/250000)⟩, ⟨areaIndex (1,4,8),true,(26369/200000)⟩, ⟨areaIndex (1,4,7),true,(137399/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 62,[18, 203, 257],⟨areaIndex (5,7,9),false,(536101/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 204, 253],⟨areaIndex (3,8,9),false,(544879/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[258, 11, 254],⟨areaIndex (4,5,9),true,(86457/250000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(163543/250000)⟩⟩,
   .regular ⟨.polynomial 64,[25],⟨areaIndex (1,2,5),true,(115857/1000000)⟩⟩, .regular ⟨.polynomial 40,[7],⟨areaIndex (0,2,5),true,(7343/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[257, 282, 293, 14, 8, 7, 271],⟨areaIndex (4,5,7),true,(147361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[254, 263, 23, 291, 15, 18, 7],⟨areaIndex (1,7,8),true,(39041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[255, 264, 24, 292, 295, 272, 26],⟨areaIndex (3,7,8),true,(25777/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[256, 265, 25, 293, 12, 271, 37],⟨areaIndex (3,8,9),true,(92177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[257, 266, 26, 294, 16, 265, 32],⟨areaIndex (7,8,9),true,(77587/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[256, 29, 11, 287, 290, 280, 24],⟨areaIndex (2,7,9),true,(95509/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(95509/1000000)⟩, ⟨areaIndex (7,8,9),true,(77587/500000)⟩, ⟨areaIndex (3,8,9),true,(92177/250000)⟩,
   ⟨areaIndex (3,7,8),true,(25777/250000)⟩, ⟨areaIndex (1,7,8),true,(39041/200000)⟩, ⟨areaIndex (4,5,7),true,(147361/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(7343/25000)⟩, ⟨areaIndex (1,2,5),true,(115857/1000000)⟩, ⟨areaIndex (2,5,9),false,(163543/250000)⟩,
   ⟨areaIndex (4,5,9),true,(86457/250000)⟩, ⟨areaIndex (3,8,9),false,(544879/1000000)⟩, ⟨areaIndex (5,7,9),false,(536101/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[215, 34, 269, 30, 38, 6, 301],⟨areaIndex (0,2,7),true,(16933/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[216, 265, 3, 27, 17, 30],⟨areaIndex (0,5,8),true,(21651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[12, 3, 271, 5, 28, 42],⟨areaIndex (3,5,7),true,(7923/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[14, 4, 267, 269, 280, 279, 277],⟨areaIndex (3,4,8),true,(62633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[15, 5, 268, 270, 1, 44],⟨areaIndex (3,5,8),true,(149401/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 271],⟨areaIndex (1,3,5),true,(351479/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 272],⟨areaIndex (2,3,5),true,(351479/500000)⟩⟩, .regular ⟨.polynomial 45,[10, 273],⟨areaIndex (3,5,9),true,(351479/500000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 307, 290],⟨areaIndex (0,2,3),true,(14279/31250)⟩⟩, .regular ⟨.polynomial 48,[28, 7, 4],⟨areaIndex (0,3,5),true,(458559/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[225, 7, 279],⟨areaIndex (5,7,9),false,(535677/1000000)⟩⟩, .regular ⟨.polynomial 2,[226, 6, 275],⟨areaIndex (3,8,9),false,(17023/31250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(17023/31250)⟩, ⟨areaIndex (5,7,9),false,(535677/1000000)⟩, ⟨areaIndex (0,3,5),true,(458559/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(14279/31250)⟩, ⟨areaIndex (3,5,9),true,(351479/500000)⟩, ⟨areaIndex (2,3,5),true,(351479/500000)⟩,
   ⟨areaIndex (1,3,5),true,(351479/500000)⟩, ⟨areaIndex (3,5,8),true,(149401/1000000)⟩, ⟨areaIndex (3,4,8),true,(62633/500000)⟩,
   ⟨areaIndex (3,5,7),true,(7923/50000)⟩, ⟨areaIndex (0,5,8),true,(21651/200000)⟩, ⟨areaIndex (0,2,7),true,(16933/62500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 49,[278, 276, 13],⟨areaIndex (5,7,9),true,(170587/500000)⟩⟩, .regular ⟨.polynomial 4,[20, 294, 304, 6, 21],⟨areaIndex (1,2,3),true,(58203/500000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 288, 29, 291, 229],⟨areaIndex (0,3,4),true,(213621/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 7, 9, 296, 225],⟨areaIndex (1,3,9),true,(162297/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 285, 8, 19, 4],⟨areaIndex (3,5,7),true,(79281/500000)⟩⟩, .regular ⟨.polynomial 52,[23, 9, 7, 42, 227],⟨areaIndex (0,5,9),true,(288171/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 282, 0, 13, 233],⟨areaIndex (0,5,8),true,(54437/500000)⟩⟩, .regular ⟨.polynomial 11,[13, 283, 43, 14, 234],⟨areaIndex (1,5,8),true,(60943/500000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 284, 12, 286, 9],⟨areaIndex (3,5,8),true,(14957/100000)⟩⟩, .regular ⟨.polynomial 13,[312, 13, 45, 302, 277],⟨areaIndex (2,5,9),true,(119899/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 323, 14, 332, 6, 28, 284],⟨areaIndex (1,5,9),true,(205219/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 290, 0, 299, 7, 28, 238],⟨areaIndex (1,4,7),true,(34421/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(34421/250000)⟩, ⟨areaIndex (1,5,9),true,(205219/1000000)⟩, ⟨areaIndex (2,5,9),true,(119899/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(14957/100000)⟩, ⟨areaIndex (1,5,8),true,(60943/500000)⟩, ⟨areaIndex (0,5,8),true,(54437/500000)⟩,
   ⟨areaIndex (0,5,9),true,(288171/1000000)⟩, ⟨areaIndex (3,5,7),true,(79281/500000)⟩, ⟨areaIndex (1,3,9),true,(162297/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(213621/1000000)⟩, ⟨areaIndex (1,2,3),true,(58203/500000)⟩, ⟨areaIndex (5,7,9),true,(170587/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 22,[41, 292, 18, 320, 332, 20, 285],⟨areaIndex (1,4,8),true,(132427/1000000)⟩⟩, .regular ⟨.polynomial 55,[17, 321, 7, 21, 40, 293, 286],⟨areaIndex (4,8,9),true,(8049/50000)⟩⟩,
   .regular ⟨.polynomial 23,[43, 13, 314, 8, 325, 3, 241],⟨areaIndex (0,1,7),true,(121263/500000)⟩⟩, .regular ⟨.polynomial 56,[12, 291, 23, 9, 323, 19, 243],⟨areaIndex (0,3,8),true,(4037/20000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 15, 18, 28, 34, 297, 238],⟨areaIndex (0,7,9),true,(6257/25000)⟩⟩, .regular ⟨.polynomial 25,[2, 328, 317],⟨areaIndex (0,1,3),true,(214263/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 11, 9],⟨areaIndex (0,3,5),true,(230147/500000)⟩⟩, .regular ⟨.polynomial 28,[330, 2, 300],⟨areaIndex (0,3,9),true,(10907/25000)⟩⟩,
   .regular ⟨.polynomial 61,[328, 13, 300],⟨areaIndex (0,4,5),true,(147437/500000)⟩⟩, .regular ⟨.polynomial 58,[8, 13, 301],⟨areaIndex (1,4,5),true,(347313/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 38, 300],⟨areaIndex (1,5,7),true,(410091/1000000)⟩⟩, .regular ⟨.polynomial 62,[18, 250, 304],⟨areaIndex (5,7,9),false,(21423/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(21423/40000)⟩, ⟨areaIndex (1,5,7),true,(410091/1000000)⟩, ⟨areaIndex (1,4,5),true,(347313/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(147437/500000)⟩, ⟨areaIndex (0,3,9),true,(10907/25000)⟩, ⟨areaIndex (0,3,5),true,(230147/500000)⟩,
   ⟨areaIndex (0,1,3),true,(214263/500000)⟩, ⟨areaIndex (0,7,9),true,(6257/25000)⟩, ⟨areaIndex (0,3,8),true,(4037/20000)⟩,
   ⟨areaIndex (0,1,7),true,(121263/500000)⟩, ⟨areaIndex (4,8,9),true,(8049/50000)⟩, ⟨areaIndex (1,4,8),true,(132427/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 31,[15, 251, 300],⟨areaIndex (3,8,9),false,(544567/1000000)⟩⟩, .regular ⟨.polynomial 32,[305, 11, 301],⟨areaIndex (4,5,9),true,(17349/50000)⟩⟩,
   .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(32651/50000)⟩⟩, .regular ⟨.polynomial 64,[25],⟨areaIndex (1,2,5),true,(58203/500000)⟩⟩,
   .regular ⟨.polynomial 40,[7],⟨areaIndex (0,2,5),true,(147437/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[304, 329, 340, 14, 8, 7, 318],⟨areaIndex (4,5,7),true,(73807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[301, 310, 23, 338, 15, 18, 7],⟨areaIndex (1,7,8),true,(1227/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[302, 311, 24, 339, 342, 319, 26],⟨areaIndex (3,7,8),true,(10319/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[303, 312, 25, 340, 12, 318, 36],⟨areaIndex (3,8,9),true,(369343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[304, 313, 26, 341, 16, 312, 32],⟨areaIndex (7,8,9),true,(7801/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[303, 29, 11, 334, 337, 327, 24],⟨areaIndex (2,7,9),true,(47763/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[262, 34, 316, 30, 38, 6, 348],⟨areaIndex (0,2,7),true,(274591/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(274591/1000000)⟩, ⟨areaIndex (2,7,9),true,(47763/500000)⟩, ⟨areaIndex (7,8,9),true,(7801/50000)⟩,
   ⟨areaIndex (3,8,9),true,(369343/1000000)⟩, ⟨areaIndex (3,7,8),true,(10319/100000)⟩, ⟨areaIndex (1,7,8),true,(1227/6250)⟩,
   ⟨areaIndex (4,5,7),true,(73807/500000)⟩, ⟨areaIndex (0,2,5),true,(147437/500000)⟩, ⟨areaIndex (1,2,5),true,(58203/500000)⟩,
   ⟨areaIndex (2,5,9),false,(32651/50000)⟩, ⟨areaIndex (4,5,9),true,(17349/50000)⟩, ⟨areaIndex (3,8,9),false,(544567/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[263, 312, 3, 27, 17, 30],⟨areaIndex (0,5,8),true,(109141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[12, 3, 318, 5, 28, 41],⟨areaIndex (3,5,7),true,(79373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[14, 4, 314, 316, 327, 326, 324],⟨areaIndex (3,4,8),true,(125297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[15, 5, 315, 317, 1, 43],⟨areaIndex (3,5,8),true,(14963/100000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 318],⟨areaIndex (1,3,5),true,(2197/3125)⟩⟩, .regular ⟨.polynomial 44,[9, 319],⟨areaIndex (2,3,5),true,(2197/3125)⟩⟩,
   .regular ⟨.polynomial 45,[10, 320],⟨areaIndex (3,5,9),true,(2197/3125)⟩⟩, .regular ⟨.polynomial 47,[7, 354, 337],⟨areaIndex (0,2,3),true,(460591/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[28, 7, 4],⟨areaIndex (0,3,5),true,(460621/1000000)⟩⟩, .regular ⟨.polynomial 1,[272, 7, 326],⟨areaIndex (5,7,9),false,(535391/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[273, 6, 322],⟨areaIndex (3,8,9),false,(544507/1000000)⟩⟩, .regular ⟨.polynomial 49,[325, 323, 13],⟨areaIndex (5,7,9),true,(17101/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(17101/50000)⟩, ⟨areaIndex (3,8,9),false,(544507/1000000)⟩, ⟨areaIndex (5,7,9),false,(535391/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(460621/1000000)⟩, ⟨areaIndex (0,2,3),true,(460591/1000000)⟩, ⟨areaIndex (3,5,9),true,(2197/3125)⟩,
   ⟨areaIndex (2,3,5),true,(2197/3125)⟩, ⟨areaIndex (1,3,5),true,(2197/3125)⟩, ⟨areaIndex (3,5,8),true,(14963/100000)⟩,
   ⟨areaIndex (3,4,8),true,(125297/1000000)⟩, ⟨areaIndex (3,5,7),true,(79373/500000)⟩, ⟨areaIndex (0,5,8),true,(109141/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 4,[20, 341, 351, 6, 21],⟨areaIndex (1,2,3),true,(116701/1000000)⟩⟩, .regular ⟨.polynomial 59,[4, 335, 29, 338, 276],⟨areaIndex (0,3,4),true,(214813/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 7, 9, 343, 272],⟨areaIndex (1,3,9),true,(10159/62500)⟩⟩, .regular ⟨.polynomial 6,[11, 332, 8, 19, 4],⟨areaIndex (3,5,7),true,(15879/100000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 9, 7, 42, 274],⟨areaIndex (0,5,9),true,(57891/200000)⟩⟩, .regular ⟨.polynomial 60,[8, 329, 0, 13, 280],⟨areaIndex (0,5,8),true,(21889/200000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 330, 43, 14, 281],⟨areaIndex (1,5,8),true,(61037/500000)⟩⟩, .regular ⟨.polynomial 12,[3, 331, 12, 333, 9],⟨areaIndex (3,5,8),true,(18713/125000)⟩⟩,
   .regular ⟨.polynomial 13,[359, 13, 45, 349, 324],⟨areaIndex (2,5,9),true,(119993/1000000)⟩⟩, .regular ⟨.polynomial 14,[16, 370, 14, 379, 6, 28, 331],⟨areaIndex (1,5,9),true,(41107/200000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 337, 0, 346, 7, 28, 285],⟨areaIndex (1,4,7),true,(13783/100000)⟩⟩, .regular ⟨.polynomial 22,[41, 339, 18, 367, 379, 20, 332],⟨areaIndex (1,4,8),true,(66403/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(66403/500000)⟩, ⟨areaIndex (1,4,7),true,(13783/100000)⟩, ⟨areaIndex (1,5,9),true,(41107/200000)⟩,
   ⟨areaIndex (2,5,9),true,(119993/1000000)⟩, ⟨areaIndex (3,5,8),true,(18713/125000)⟩, ⟨areaIndex (1,5,8),true,(61037/500000)⟩,
   ⟨areaIndex (0,5,8),true,(21889/200000)⟩, ⟨areaIndex (0,5,9),true,(57891/200000)⟩, ⟨areaIndex (3,5,7),true,(15879/100000)⟩,
   ⟨areaIndex (1,3,9),true,(10159/62500)⟩, ⟨areaIndex (0,3,4),true,(214813/1000000)⟩, ⟨areaIndex (1,2,3),true,(116701/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 55,[17, 368, 7, 21, 40, 340, 333],⟨areaIndex (4,8,9),true,(161593/1000000)⟩⟩, .regular ⟨.polynomial 23,[43, 13, 361, 8, 372, 3, 288],⟨areaIndex (0,1,7),true,(122341/500000)⟩⟩,
   .regular ⟨.polynomial 56,[12, 338, 23, 9, 370, 19, 290],⟨areaIndex (0,3,8),true,(20233/100000)⟩⟩, .regular ⟨.polynomial 57,[19, 15, 18, 28, 34, 344, 285],⟨areaIndex (0,7,9),true,(15777/62500)⟩⟩,
   .regular ⟨.polynomial 25,[2, 375, 364],⟨areaIndex (0,1,3),true,(215341/500000)⟩⟩, .regular ⟨.polynomial 27,[2, 11, 9],⟨areaIndex (0,3,5),true,(461479/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[377, 2, 347],⟨areaIndex (0,3,9),true,(13701/31250)⟩⟩, .regular ⟨.polynomial 61,[375, 13, 347],⟨areaIndex (0,4,5),true,(59089/200000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 13, 348],⟨areaIndex (1,4,5),true,(8697/25000)⟩⟩, .regular ⟨.polynomial 29,[14, 38, 347],⟨areaIndex (1,5,7),true,(205697/500000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 297, 351],⟨areaIndex (5,7,9),false,(535347/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 298, 347],⟨areaIndex (3,8,9),false,(544433/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(544433/1000000)⟩, ⟨areaIndex (5,7,9),false,(535347/1000000)⟩, ⟨areaIndex (1,5,7),true,(205697/500000)⟩,
   ⟨areaIndex (1,4,5),true,(8697/25000)⟩, ⟨areaIndex (0,4,5),true,(59089/200000)⟩, ⟨areaIndex (0,3,9),true,(13701/31250)⟩,
   ⟨areaIndex (0,3,5),true,(461479/1000000)⟩, ⟨areaIndex (0,1,3),true,(215341/500000)⟩, ⟨areaIndex (0,7,9),true,(15777/62500)⟩,
   ⟨areaIndex (0,3,8),true,(20233/100000)⟩, ⟨areaIndex (0,1,7),true,(122341/500000)⟩, ⟨areaIndex (4,8,9),true,(161593/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 32,[352, 11, 348],⟨areaIndex (4,5,9),true,(347593/1000000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(652407/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[25],⟨areaIndex (1,2,5),true,(116701/1000000)⟩⟩, .regular ⟨.polynomial 40,[7],⟨areaIndex (0,2,5),true,(59089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[351, 376, 387, 14, 8, 7, 365],⟨areaIndex (4,5,7),true,(591/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[348, 357, 23, 385, 15, 18, 7],⟨areaIndex (1,7,8),true,(196959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[349, 358, 24, 386, 389, 366, 26],⟨areaIndex (3,7,8),true,(4129/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[350, 359, 25, 387, 12, 365, 36],⟨areaIndex (3,8,9),true,(36969/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[351, 360, 26, 388, 16, 359, 32],⟨areaIndex (7,8,9),true,(78243/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[350, 29, 11, 381, 384, 374, 24],⟨areaIndex (2,7,9),true,(19107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[309, 34, 363, 30, 38, 6, 395],⟨areaIndex (0,2,7),true,(276641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[310, 359, 3, 27, 17, 30],⟨areaIndex (0,5,8),true,(54787/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(54787/500000)⟩, ⟨areaIndex (0,2,7),true,(276641/1000000)⟩, ⟨areaIndex (2,7,9),true,(19107/200000)⟩,
   ⟨areaIndex (7,8,9),true,(78243/500000)⟩, ⟨areaIndex (3,8,9),true,(36969/100000)⟩, ⟨areaIndex (3,7,8),true,(4129/40000)⟩,
   ⟨areaIndex (1,7,8),true,(196959/1000000)⟩, ⟨areaIndex (4,5,7),true,(591/4000)⟩, ⟨areaIndex (0,2,5),true,(59089/200000)⟩,
   ⟨areaIndex (1,2,5),true,(116701/1000000)⟩, ⟨areaIndex (2,5,9),false,(652407/1000000)⟩, ⟨areaIndex (4,5,9),true,(347593/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[12, 3, 365, 5, 28, 41],⟨areaIndex (3,5,7),true,(158869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[14, 4, 361, 363, 374, 373, 371],⟨areaIndex (3,4,8),true,(125311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[15, 5, 362, 364, 1, 43],⟨areaIndex (3,5,8),true,(14973/100000)⟩⟩, .regular ⟨.polynomial 43,[8, 365],⟨areaIndex (1,3,5),true,(28123/40000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 366],⟨areaIndex (2,3,5),true,(28123/40000)⟩⟩, .regular ⟨.polynomial 45,[10, 367],⟨areaIndex (3,5,9),true,(28123/40000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 401, 384],⟨areaIndex (0,2,3),true,(462641/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 7, 4],⟨areaIndex (0,3,5),true,(230817/500000)⟩⟩,
   .regular ⟨.polynomial 1,[319, 7, 373],⟨areaIndex (5,7,9),false,(133817/250000)⟩⟩, .regular ⟨.polynomial 2,[320, 6, 369],⟨areaIndex (3,8,9),false,(544407/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[372, 370, 13],⟨areaIndex (5,7,9),true,(171243/500000)⟩⟩, .regular ⟨.polynomial 4,[20, 388, 398, 6, 21],⟨areaIndex (1,2,3),true,(58429/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(58429/500000)⟩, ⟨areaIndex (5,7,9),true,(171243/500000)⟩, ⟨areaIndex (3,8,9),false,(544407/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(133817/250000)⟩, ⟨areaIndex (0,3,5),true,(230817/500000)⟩, ⟨areaIndex (0,2,3),true,(462641/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(28123/40000)⟩, ⟨areaIndex (2,3,5),true,(28123/40000)⟩, ⟨areaIndex (1,3,5),true,(28123/40000)⟩,
   ⟨areaIndex (3,5,8),true,(14973/100000)⟩, ⟨areaIndex (3,4,8),true,(125311/1000000)⟩, ⟨areaIndex (3,5,7),true,(158869/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 59,[4, 382, 29, 385, 323],⟨areaIndex (0,3,4),true,(107713/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 7, 9, 390, 319],⟨areaIndex (1,3,9),true,(81337/500000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 379, 8, 19, 4],⟨areaIndex (3,5,7),true,(19861/125000)⟩⟩, .regular ⟨.polynomial 52,[23, 9, 7, 42, 321],⟨areaIndex (0,5,9),true,(290091/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 376, 0, 13, 327],⟨areaIndex (0,5,8),true,(109723/1000000)⟩⟩, .regular ⟨.polynomial 11,[13, 377, 43, 14, 328],⟨areaIndex (1,5,8),true,(24433/200000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 378, 12, 380, 9],⟨areaIndex (3,5,8),true,(149761/1000000)⟩⟩, .regular ⟨.polynomial 13,[406, 13, 45, 396, 371],⟨areaIndex (2,5,9),true,(120039/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 417, 14, 426, 6, 28, 378],⟨areaIndex (1,5,9),true,(102847/500000)⟩⟩, .regular ⟨.polynomial 54,[17, 384, 0, 393, 7, 28, 332],⟨areaIndex (1,4,7),true,(27581/200000)⟩⟩,
   .regular ⟨.polynomial 23,[41, 11, 406, 6, 417, 1, 333],⟨areaIndex (0,1,7),true,(15373/62500)⟩⟩, .regular ⟨.polynomial 56,[10, 383, 21, 7, 415, 17, 335],⟨areaIndex (0,3,8),true,(202569/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(202569/1000000)⟩, ⟨areaIndex (0,1,7),true,(15373/62500)⟩, ⟨areaIndex (1,4,7),true,(27581/200000)⟩,
   ⟨areaIndex (1,5,9),true,(102847/500000)⟩, ⟨areaIndex (2,5,9),true,(120039/1000000)⟩, ⟨areaIndex (3,5,8),true,(149761/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(24433/200000)⟩, ⟨areaIndex (0,5,8),true,(109723/1000000)⟩, ⟨areaIndex (0,5,9),true,(290091/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(19861/125000)⟩, ⟨areaIndex (1,3,9),true,(81337/500000)⟩, ⟨areaIndex (0,3,4),true,(107713/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 57,[17, 13, 16, 26, 32, 389, 330],⟨areaIndex (0,7,9),true,(63403/250000)⟩⟩, .regular ⟨.polynomial 27,[1, 8, 6],⟨areaIndex (0,3,5),true,(462053/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[421, 1, 391],⟨areaIndex (0,3,9),true,(109903/250000)⟩⟩, .regular ⟨.polynomial 61,[419, 10, 391],⟨areaIndex (0,4,5),true,(295723/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 34, 390],⟨areaIndex (1,5,7),true,(103031/250000)⟩⟩, .regular ⟨.polynomial 62,[14, 340, 394],⟨areaIndex (5,7,9),false,(535249/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 341, 390],⟨areaIndex (3,8,9),false,(68047/125000)⟩⟩, .regular ⟨.polynomial 40,[3],⟨areaIndex (0,2,5),true,(295723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[387, 396, 15, 424, 9, 10, 3],⟨areaIndex (1,7,8),true,(49331/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[388, 397, 16, 425, 428, 405, 18],⟨areaIndex (3,7,8),true,(103241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[389, 398, 17, 426, 7, 404, 28],⟨areaIndex (3,8,9),true,(369879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[390, 399, 18, 427, 10, 398, 24],⟨areaIndex (7,8,9),true,(78371/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(78371/500000)⟩, ⟨areaIndex (3,8,9),true,(369879/1000000)⟩, ⟨areaIndex (3,7,8),true,(103241/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(49331/250000)⟩, ⟨areaIndex (0,2,5),true,(295723/1000000)⟩, ⟨areaIndex (3,8,9),false,(68047/125000)⟩,
   ⟨areaIndex (5,7,9),false,(535249/1000000)⟩, ⟨areaIndex (1,5,7),true,(103031/250000)⟩, ⟨areaIndex (0,4,5),true,(295723/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(109903/250000)⟩, ⟨areaIndex (0,3,5),true,(462053/1000000)⟩, ⟨areaIndex (0,7,9),true,(63403/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[389, 21, 7, 420, 423, 413, 16],⟨areaIndex (2,7,9),true,(95539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[348, 26, 402, 22, 30, 5, 434],⟨areaIndex (0,2,7),true,(277783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[349, 398, 3, 19, 12, 22],⟨areaIndex (0,5,8),true,(13723/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[8, 3, 404, 5, 20, 33],⟨areaIndex (3,5,7),true,(158923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[10, 4, 400, 402, 413, 412, 410],⟨areaIndex (3,4,8),true,(125317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[11, 5, 401, 403, 1, 35],⟨areaIndex (3,5,8),true,(37443/250000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 404],⟨areaIndex (1,3,5),true,(703091/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 405],⟨areaIndex (3,5,9),true,(703091/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 439, 422],⟨areaIndex (0,2,3),true,(463783/1000000)⟩⟩, .regular ⟨.polynomial 48,[21, 6, 3],⟨areaIndex (0,3,5),true,(3697/8000)⟩⟩,
   .regular ⟨.polynomial 1,[357, 6, 411],⟨areaIndex (5,7,9),false,(267607/500000)⟩⟩, .regular ⟨.polynomial 2,[358, 5, 407],⟨areaIndex (3,8,9),false,(108873/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(108873/200000)⟩, ⟨areaIndex (5,7,9),false,(267607/500000)⟩, ⟨areaIndex (0,3,5),true,(3697/8000)⟩,
   ⟨areaIndex (0,2,3),true,(463783/1000000)⟩, ⟨areaIndex (3,5,9),true,(703091/1000000)⟩, ⟨areaIndex (1,3,5),true,(703091/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(37443/250000)⟩, ⟨areaIndex (3,4,8),true,(125317/1000000)⟩, ⟨areaIndex (3,5,7),true,(158923/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(13723/125000)⟩, ⟨areaIndex (0,2,7),true,(277783/1000000)⟩, ⟨areaIndex (2,7,9),true,(95539/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 49,[410, 408, 12],⟨areaIndex (5,7,9),true,(171371/500000)⟩⟩, .regular ⟨.polynomial 59,[3, 419, 22, 422, 360],⟨areaIndex (0,3,4),true,(215739/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 415, 6, 16, 2],⟨areaIndex (3,5,7),true,(158931/1000000)⟩⟩, .regular ⟨.polynomial 52,[19, 7, 5, 31, 357],⟨areaIndex (0,5,9),true,(363/1250)⟩⟩,
   .regular ⟨.polynomial 60,[6, 412, 0, 10, 363],⟨areaIndex (0,5,8),true,(21971/200000)⟩⟩, .regular ⟨.polynomial 11,[10, 413, 32, 11, 364],⟨areaIndex (1,5,8),true,(3819/31250)⟩⟩,
   .regular ⟨.polynomial 12,[3, 414, 10, 416, 7],⟨areaIndex (3,5,8),true,(74893/500000)⟩⟩, .regular ⟨.polynomial 13,[442, 11, 34, 432, 407],⟨areaIndex (2,5,9),true,(60031/500000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 416, 15, 4, 448, 12, 368],⟨areaIndex (0,3,8),true,(202687/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 8, 11, 20, 25, 422, 363],⟨areaIndex (0,7,9),true,(254257/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 5, 3],⟨areaIndex (0,3,5),true,(57791/125000)⟩⟩, .regular ⟨.polynomial 28,[454, 1, 424],⟨areaIndex (0,3,9),true,(440257/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(440257/1000000)⟩, ⟨areaIndex (0,3,5),true,(57791/125000)⟩, ⟨areaIndex (0,7,9),true,(254257/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(202687/1000000)⟩, ⟨areaIndex (2,5,9),true,(60031/500000)⟩, ⟨areaIndex (3,5,8),true,(74893/500000)⟩,
   ⟨areaIndex (1,5,8),true,(3819/31250)⟩, ⟨areaIndex (0,5,8),true,(21971/200000)⟩, ⟨areaIndex (0,5,9),true,(363/1250)⟩,
   ⟨areaIndex (3,5,7),true,(158931/1000000)⟩, ⟨areaIndex (0,3,4),true,(215739/1000000)⟩, ⟨areaIndex (5,7,9),true,(171371/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 61,[452, 7, 424],⟨areaIndex (0,4,5),true,(59171/200000)⟩⟩, .regular ⟨.polynomial 29,[7, 28, 423],⟨areaIndex (1,5,7),true,(103133/250000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 373, 427],⟨areaIndex (5,7,9),false,(267603/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 374, 423],⟨areaIndex (3,8,9),false,(544351/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3],⟨areaIndex (0,2,5),true,(59171/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[420, 429, 12, 457, 460, 437, 14],⟨areaIndex (3,7,8),true,(103247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[421, 430, 13, 458, 6, 436, 22],⟨areaIndex (3,8,9),true,(184991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[422, 431, 14, 459, 9, 430, 18],⟨areaIndex (7,8,9),true,(78441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[421, 17, 6, 452, 455, 445, 12],⟨areaIndex (2,7,9),true,(95541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[380, 20, 434, 18, 24, 4, 466],⟨areaIndex (0,2,7),true,(17401/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[381, 430, 3, 15, 11, 18],⟨areaIndex (0,5,8),true,(27471/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[7, 3, 436, 5, 16, 27],⟨areaIndex (3,5,7),true,(31789/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(31789/200000)⟩, ⟨areaIndex (0,5,8),true,(27471/250000)⟩, ⟨areaIndex (0,2,7),true,(17401/62500)⟩,
   ⟨areaIndex (2,7,9),true,(95541/1000000)⟩, ⟨areaIndex (7,8,9),true,(78441/500000)⟩, ⟨areaIndex (3,8,9),true,(184991/500000)⟩,
   ⟨areaIndex (3,7,8),true,(103247/1000000)⟩, ⟨areaIndex (0,2,5),true,(59171/200000)⟩, ⟨areaIndex (3,8,9),false,(544351/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(267603/500000)⟩, ⟨areaIndex (1,5,7),true,(103133/250000)⟩, ⟨areaIndex (0,4,5),true,(59171/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[9, 4, 432, 434, 445, 444, 442],⟨areaIndex (3,4,8),true,(3133/25000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[10, 5, 433, 435, 1, 29],⟨areaIndex (3,5,8),true,(149791/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 436],⟨areaIndex (3,5,9),true,(703097/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 470, 453],⟨areaIndex (0,2,3),true,(14513/31250)⟩⟩,
   .regular ⟨.polynomial 48,[19, 5, 2],⟨areaIndex (0,3,5),true,(231181/500000)⟩⟩, .regular ⟨.polynomial 1,[388, 5, 442],⟨areaIndex (5,7,9),false,(66899/125000)⟩⟩,
   .regular ⟨.polynomial 2,[389, 4, 438],⟨areaIndex (3,8,9),false,(272173/500000)⟩⟩, .regular ⟨.polynomial 49,[441, 439, 11],⟨areaIndex (5,7,9),true,(171441/500000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 450, 20, 453, 391],⟨areaIndex (0,3,4),true,(2159/10000)⟩⟩, .regular ⟨.polynomial 6,[7, 446, 6, 15, 2],⟨areaIndex (3,5,7),true,(39737/250000)⟩⟩,
   .regular ⟨.polynomial 52,[17, 7, 5, 26, 388],⟨areaIndex (0,5,9),true,(290547/1000000)⟩⟩, .regular ⟨.polynomial 60,[6, 443, 0, 9, 394],⟨areaIndex (0,5,8),true,(54959/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(54959/500000)⟩, ⟨areaIndex (0,5,9),true,(290547/1000000)⟩, ⟨areaIndex (3,5,7),true,(39737/250000)⟩,
   ⟨areaIndex (0,3,4),true,(2159/10000)⟩, ⟨areaIndex (5,7,9),true,(171441/500000)⟩, ⟨areaIndex (3,8,9),false,(272173/500000)⟩,
   ⟨areaIndex (5,7,9),false,(66899/125000)⟩, ⟨areaIndex (0,3,5),true,(231181/500000)⟩, ⟨areaIndex (0,2,3),true,(14513/31250)⟩,
   ⟨areaIndex (3,5,9),true,(703097/1000000)⟩, ⟨areaIndex (3,5,8),true,(149791/1000000)⟩, ⟨areaIndex (3,4,8),true,(3133/25000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 12,[2, 444, 9, 446, 6],⟨areaIndex (3,5,8),true,(149797/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 445, 12, 2, 477, 10, 397],⟨areaIndex (0,3,8),true,(40549/200000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 6, 9, 17, 21, 451, 392],⟨areaIndex (0,7,9),true,(254607/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 3, 2],⟨areaIndex (0,3,5),true,(23123/50000)⟩⟩,
   .regular ⟨.polynomial 28,[483, 1, 453],⟨areaIndex (0,3,9),true,(440607/1000000)⟩⟩, .regular ⟨.polynomial 61,[481, 5, 453],⟨areaIndex (0,4,5),true,(147959/500000)⟩⟩,
   .regular ⟨.polynomial 62,[401, 455, 10],⟨areaIndex (3,5,7),false,(70251/200000)⟩⟩, .regular ⟨.polynomial 62,[9, 402, 456],⟨areaIndex (5,7,9),false,(535189/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 403, 452],⟨areaIndex (3,8,9),false,(27217/50000)⟩⟩, .regular ⟨.polynomial 36,[18],⟨areaIndex (3,4,5),false,(2213/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[449, 458, 10, 486, 489, 466, 12],⟨areaIndex (3,7,8),true,(413/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[450, 459, 11, 487, 6, 465, 20],⟨areaIndex (3,8,9),true,(370037/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(370037/1000000)⟩, ⟨areaIndex (3,7,8),true,(413/4000)⟩, ⟨areaIndex (3,4,5),false,(2213/12500)⟩,
   ⟨areaIndex (3,8,9),false,(27217/50000)⟩, ⟨areaIndex (5,7,9),false,(535189/1000000)⟩, ⟨areaIndex (3,5,7),false,(70251/200000)⟩,
   ⟨areaIndex (0,4,5),true,(147959/500000)⟩, ⟨areaIndex (0,3,9),true,(440607/1000000)⟩, ⟨areaIndex (0,3,5),true,(23123/50000)⟩,
   ⟨areaIndex (0,7,9),true,(254607/1000000)⟩, ⟨areaIndex (0,3,8),true,(40549/200000)⟩, ⟨areaIndex (3,5,8),true,(149797/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[451, 460, 12, 488, 9, 459, 16],⟨areaIndex (7,8,9),true,(78479/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[408, 457, 1, 12, 9, 14],⟨areaIndex (0,5,8),true,(27483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[5, 1, 463, 3, 13, 23],⟨areaIndex (3,5,7),true,(31791/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[7, 2, 459, 461, 0, 24],⟨areaIndex (3,5,8),true,(149799/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(149799/1000000)⟩, ⟨areaIndex (3,5,7),true,(31791/200000)⟩, ⟨areaIndex (0,5,8),true,(27483/250000)⟩,
   ⟨areaIndex (7,8,9),true,(78479/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(23123/50000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(40549/200000)⟩,
   ⟨areaIndex (0,3,9),true,(440607/1000000)⟩, ⟨areaIndex (0,4,5),true,(147959/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(27483/250000)⟩, ⟨areaIndex (0,7,9),true,(254607/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(2213/12500)⟩, ⟨areaIndex (3,5,7),false,(70251/200000)⟩, ⟨areaIndex (3,5,8),true,(149799/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(703097/1000000)⟩, ⟨areaIndex (3,7,8),true,(413/4000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(171441/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmmmStage0
