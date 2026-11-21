module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpppppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((24457/200000),(70401/100000)), ((26489/250000),(589857/1000000)), ((93/250),(866209/1000000)), ((208043/500000),(907/1000)), ((58021/200000),(153611/250000)), ((362967/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((52379/125000),(866209/1000000)), ((122327/1000000),(111901/200000)), ((67539/500000),(324/625)), ((315149/1000000),(54559/62500)), ((799789/1000000),(1)), ((211889/1000000),(373939/500000))]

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
  [⟨areaIndex (2,5,9),false,(113276327/125000000)⟩, ⟨areaIndex (2,4,9),false,(68924746881/100000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(140455753/200000000)⟩, ⟨areaIndex (1,5,9),false,(121660770171/125000000000)⟩, ⟨areaIndex (1,4,5),false,(153611/250000)⟩,
   ⟨areaIndex (1,3,5),false,(247536523/250000000)⟩, ⟨areaIndex (1,3,4),false,(408711089593/500000000000)⟩, ⟨areaIndex (0,3,5),false,(175543/200000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,4),false,(60716649387/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(58021/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(387842591/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(6286902021/20000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (113276327/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (68924746881/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (140455753/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (121660770171/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (153611/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (247536523/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (408711089593/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (175543/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (60716649387/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (58021/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (387842591/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (6286902021/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 0 2 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 4 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 4 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 2 3 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 3 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 5 7 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 1 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 3 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 9 1 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 7 1 2 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 8 1 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 1 2 3 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (5,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,1,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,1,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,2,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,3,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,4,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (3,5,7) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (5,7,9) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 7 2 3 5 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 7 0 1 3 4

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 3 7 1 2 5 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 4 7 1 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 9 2 3 4 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,1,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (2,3,4,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,7,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def terms62 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation63 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 3 4 5 7 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 4 5 7 8 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((1),[(5,7,9),(4,5,7)]), ((-1023/1000),[(5,7,9)]), ((1023/1000),[(4,7,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation68 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 4 3 5 7 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 5 9 1 2 4 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,3,5,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,3,4,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 5 7 0 1 4 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 5 9 1 2 4 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,1,4,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (1,4,9) 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 8 1 3 4 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,5,8,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hbox hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 31, 28],⟨areaIndex (3,4,7),false,(516279/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 27, 24],⟨areaIndex (5,7,9),false,(720211/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 27, 57, 45, 11],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 3,[32, 26, 31, 28, 4],⟨areaIndex (2,5,7),true,(26557/200000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 25, 34, 26, 7],⟨areaIndex (3,5,9),true,(104219/1000000)⟩⟩, .regular ⟨.polynomial 5,[59, 41, 55, 47, 15],⟨areaIndex (3,4,8),true,(5107/50000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 31, 54, 3, 10],⟨areaIndex (0,2,5),true,(3017/31250)⟩⟩, .regular ⟨.polynomial 7,[36, 2, 32, 29, 9],⟨areaIndex (4,5,9),true,(24543/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 19, 33, 21, 6],⟨areaIndex (2,5,8),true,(106761/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 1, 34, 30, 10],⟨areaIndex (3,5,9),true,(106887/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 50, 38, 71, 61, 56, 17],⟨areaIndex (0,2,7),true,(6203/62500)⟩⟩, .regular ⟨.polynomial 11,[40, 51, 27, 57, 39, 52, 18],⟨areaIndex (2,5,7),true,(71853/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(71853/500000)⟩, ⟨areaIndex (0,2,7),true,(6203/62500)⟩, ⟨areaIndex (3,5,9),true,(106887/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(106761/1000000)⟩, ⟨areaIndex (4,5,9),true,(24543/250000)⟩, ⟨areaIndex (0,2,5),true,(3017/31250)⟩,
   ⟨areaIndex (3,4,8),true,(5107/50000)⟩, ⟨areaIndex (3,5,9),true,(104219/1000000)⟩, ⟨areaIndex (2,5,7),true,(26557/200000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (5,7,9),false,(720211/1000000)⟩, ⟨areaIndex (3,4,7),false,(516279/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[28, 51, 24, 54, 4, 52, 18],⟨areaIndex (4,7,9),true,(144711/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 58, 38, 55, 43, 51, 15],⟨areaIndex (1,4,9),true,(315981/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 50, 27, 56, 33, 51, 19],⟨areaIndex (3,7,8),true,(57503/500000)⟩⟩, .regular ⟨.polynomial 15,[28, 1, 26, 52, 27, 51, 20],⟨areaIndex (7,8,9),true,(10413/100000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 61, 49, 45, 51, 44, 17],⟨areaIndex (1,5,7),true,(17043/100000)⟩⟩, .regular ⟨.polynomial 17,[35, 10, 64, 49, 69, 5, 17],⟨areaIndex (0,3,7),true,(95877/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 61, 1, 48, 58, 43, 24],⟨areaIndex (2,7,9),true,(107397/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 6, 54, 47, 62, 35, 19],⟨areaIndex (1,4,7),true,(23339/200000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 33, 0, 39, 60, 35, 19],⟨areaIndex (1,5,8),true,(107637/1000000)⟩⟩, .regular ⟨.polynomial 21,[67, 33, 61, 46, 65, 11, 25],⟨areaIndex (2,3,7),true,(20637/200000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 69, 3],⟨areaIndex (0,2,9),true,(59929/200000)⟩⟩, .regular ⟨.polynomial 23,[76, 73, 17],⟨areaIndex (0,3,4),true,(14407/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(14407/50000)⟩, ⟨areaIndex (0,2,9),true,(59929/200000)⟩, ⟨areaIndex (2,3,7),true,(20637/200000)⟩,
   ⟨areaIndex (1,5,8),true,(107637/1000000)⟩, ⟨areaIndex (1,4,7),true,(23339/200000)⟩, ⟨areaIndex (2,7,9),true,(107397/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(95877/1000000)⟩, ⟨areaIndex (1,5,7),true,(17043/100000)⟩, ⟨areaIndex (7,8,9),true,(10413/100000)⟩,
   ⟨areaIndex (3,7,8),true,(57503/500000)⟩, ⟨areaIndex (1,4,9),true,(315981/1000000)⟩, ⟨areaIndex (4,7,9),true,(144711/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[64, 58, 9],⟨areaIndex (1,3,8),true,(150503/500000)⟩⟩, .regular ⟨.polynomial 25,[61, 4, 40],⟨areaIndex (1,4,5),true,(293637/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 59, 13],⟨areaIndex (1,4,9),true,(177203/500000)⟩⟩, .regular ⟨.polynomial 27,[61, 60, 11],⟨areaIndex (1,8,9),true,(29013/100000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 52, 13],⟨areaIndex (2,3,8),true,(311191/1000000)⟩⟩, .regular ⟨.polynomial 29,[56, 20, 44],⟨areaIndex (2,4,5),true,(292761/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[58, 11, 17],⟨areaIndex (2,4,9),true,(86277/250000)⟩⟩, .regular ⟨.polynomial 31,[19, 31, 12],⟨areaIndex (5,7,9),false,(163777/250000)⟩⟩,
   .regular ⟨.polynomial 32,[51, 17, 45],⟨areaIndex (3,5,7),true,(150503/500000)⟩⟩, .regular ⟨.polynomial 33,[46, 44, 17],⟨areaIndex (5,7,9),true,(29013/100000)⟩⟩,
   .regular ⟨.polynomial 34,[10],⟨areaIndex (0,1,3),false,(35593/50000)⟩⟩, .regular ⟨.polynomial 35,[95],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(35593/50000)⟩, ⟨areaIndex (5,7,9),true,(29013/100000)⟩,
   ⟨areaIndex (3,5,7),true,(150503/500000)⟩, ⟨areaIndex (5,7,9),false,(163777/250000)⟩, ⟨areaIndex (2,4,9),true,(86277/250000)⟩,
   ⟨areaIndex (2,4,5),true,(292761/1000000)⟩, ⟨areaIndex (2,3,8),true,(311191/1000000)⟩, ⟨areaIndex (1,8,9),true,(29013/100000)⟩,
   ⟨areaIndex (1,4,9),true,(177203/500000)⟩, ⟨areaIndex (1,4,5),true,(293637/1000000)⟩, ⟨areaIndex (1,3,8),true,(150503/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(163723/250000)⟩⟩, .regular ⟨.polynomial 37,[29],⟨areaIndex (2,5,9),false,(225457/250000)⟩⟩,
   .regular ⟨.polynomial 37,[63],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 38 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [55, 7] ⟨areaIndex (4,5,9),true,(50167/500000)⟩,
   .regular ⟨.polynomial 39,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 81, 23, 99, 18, 84, 71],⟨areaIndex (2,7,9),true,(29999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[51, 0, 89, 31, 95, 13, 59],⟨areaIndex (3,7,8),true,(61119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[51, 62, 92, 96, 105, 89, 40],⟨areaIndex (1,2,8),true,(1179/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[52, 63, 93, 97, 91, 62, 10],⟨areaIndex (7,8,9),true,(113887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[51, 12, 28, 85, 88, 75, 70],⟨areaIndex (2,7,9),true,(149449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[51, 61, 25, 82, 90, 74, 34],⟨areaIndex (2,7,8),true,(50337/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[51, 13, 80, 30, 89, 69, 68],⟨areaIndex (3,4,7),true,(18089/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(18089/100000)⟩, ⟨areaIndex (2,7,8),true,(50337/500000)⟩, ⟨areaIndex (2,7,9),true,(149449/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(113887/1000000)⟩, ⟨areaIndex (1,2,8),true,(1179/12500)⟩, ⟨areaIndex (3,7,8),true,(61119/500000)⟩,
   ⟨areaIndex (2,7,9),true,(29999/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,5,9),true,(50167/500000)⟩,
   ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,5,9),false,(225457/250000)⟩, ⟨areaIndex (2,4,5),false,(163723/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[52, 59, 20, 27, 90, 70, 69],⟨areaIndex (3,4,8),true,(30293/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[52, 1, 77, 27, 5, 24, 85],⟨areaIndex (1,7,8),true,(24177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[51, 37, 4, 78, 112, 110, 107],⟨areaIndex (0,1,7),true,(158427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[52, 38, 5, 79, 107, 28],⟨areaIndex (0,2,7),true,(10859/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[53, 39, 6, 80, 49, 26, 87],⟨areaIndex (1,5,7),true,(9027/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[54, 40, 7, 81, 23, 78],⟨areaIndex (2,5,7),true,(491/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[55, 41, 8, 82, 17, 15],⟨areaIndex (4,5,7),false,(465817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[56, 42, 9, 83, 17, 15],⟨areaIndex (5,7,9),false,(562847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 69, 70, 71, 116, 115, 5],⟨areaIndex (0,1,8),true,(143197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 70, 71, 72, 113, 50, 5],⟨areaIndex (0,2,8),true,(4451/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 71, 72, 73, 79, 48, 76],⟨areaIndex (3,8,9),true,(23943/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[3, 14, 70, 72, 56, 103, 102],⟨areaIndex (1,2,8),true,(95521/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(95521/1000000)⟩, ⟨areaIndex (3,8,9),true,(23943/250000)⟩, ⟨areaIndex (0,2,8),true,(4451/31250)⟩,
   ⟨areaIndex (0,1,8),true,(143197/1000000)⟩, ⟨areaIndex (5,7,9),false,(562847/1000000)⟩, ⟨areaIndex (4,5,7),false,(465817/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(491/3125)⟩, ⟨areaIndex (1,5,7),true,(9027/40000)⟩, ⟨areaIndex (0,2,7),true,(10859/100000)⟩,
   ⟨areaIndex (0,1,7),true,(158427/1000000)⟩, ⟨areaIndex (1,7,8),true,(24177/200000)⟩, ⟨areaIndex (3,4,8),true,(30293/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 15, 71, 73, 6, 85],⟨areaIndex (2,5,8),true,(140631/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 74],⟨areaIndex (1,3,5),true,(144147/200000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 75],⟨areaIndex (1,5,9),true,(144147/200000)⟩⟩, .regular ⟨.polynomial 42,[16, 76],⟨areaIndex (2,5,9),true,(175131/250000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 46, 104],⟨areaIndex (0,1,3),true,(43413/125000)⟩⟩, .regular ⟨.polynomial 44,[8, 115, 101],⟨areaIndex (0,1,4),true,(329197/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 116, 93],⟨areaIndex (0,2,4),true,(20527/62500)⟩⟩, .regular ⟨.polynomial 46,[120, 117, 18],⟨areaIndex (0,3,4),true,(76793/250000)⟩⟩,
   .regular ⟨.polynomial 47,[108, 48, 20],⟨areaIndex (1,3,4),true,(78117/200000)⟩⟩, .regular ⟨.polynomial 0,[47, 97, 21],⟨areaIndex (2,3,4),true,(15083/40000)⟩⟩,
   .regular ⟨.polynomial 48,[97, 9, 85],⟨areaIndex (2,4,5),true,(326631/1000000)⟩⟩, .regular ⟨.polynomial 49,[99, 25, 58],⟨areaIndex (2,4,9),true,(9679/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(9679/25000)⟩, ⟨areaIndex (2,4,5),true,(326631/1000000)⟩, ⟨areaIndex (2,3,4),true,(15083/40000)⟩,
   ⟨areaIndex (1,3,4),true,(78117/200000)⟩, ⟨areaIndex (0,3,4),true,(76793/250000)⟩, ⟨areaIndex (0,2,4),true,(20527/62500)⟩,
   ⟨areaIndex (0,1,4),true,(329197/1000000)⟩, ⟨areaIndex (0,1,3),true,(43413/125000)⟩, ⟨areaIndex (2,5,9),true,(175131/250000)⟩,
   ⟨areaIndex (1,5,9),true,(144147/200000)⟩, ⟨areaIndex (1,3,5),true,(144147/200000)⟩, ⟨areaIndex (2,5,8),true,(140631/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[91, 29, 85],⟨areaIndex (3,5,7),true,(154119/500000)⟩⟩, .regular ⟨.polynomial 51,[86, 84, 28],⟨areaIndex (5,7,9),true,(299887/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[136, 2, 7, 117, 83],⟨areaIndex (1,2,4),true,(95893/1000000)⟩⟩, .regular ⟨.polynomial 2,[137, 11, 68, 118, 84],⟨areaIndex (1,2,5),true,(106811/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 30, 104, 12, 77],⟨areaIndex (2,5,7),true,(5167/31250)⟩⟩, .regular ⟨.polynomial 53,[24, 88, 14, 90, 21],⟨areaIndex (1,5,8),true,(19547/125000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 68, 14, 100, 37],⟨areaIndex (4,5,9),true,(110321/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 90, 15, 92, 23],⟨areaIndex (2,5,8),true,(35767/250000)⟩⟩,
   .regular ⟨.polynomial 9,[110, 1, 16, 101, 81],⟨areaIndex (3,5,9),true,(109407/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 121, 97, 127, 109, 19, 45],⟨areaIndex (2,5,7),true,(42771/250000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 118, 95, 13, 101, 62, 87],⟨areaIndex (3,7,8),true,(123433/1000000)⟩⟩, .regular ⟨.polynomial 15,[96, 56, 94, 63, 9, 119, 88],⟨areaIndex (7,8,9),true,(116693/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(116693/1000000)⟩, ⟨areaIndex (3,7,8),true,(123433/1000000)⟩, ⟨areaIndex (2,5,7),true,(42771/250000)⟩,
   ⟨areaIndex (3,5,9),true,(109407/1000000)⟩, ⟨areaIndex (2,5,8),true,(35767/250000)⟩, ⟨areaIndex (4,5,9),true,(110321/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(19547/125000)⟩, ⟨areaIndex (2,5,7),true,(5167/31250)⟩, ⟨areaIndex (1,2,5),true,(106811/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(95893/1000000)⟩, ⟨areaIndex (5,7,9),true,(299887/1000000)⟩, ⟨areaIndex (3,5,7),true,(154119/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[3, 128, 20, 124, 114, 31, 43],⟨areaIndex (1,7,9),true,(53093/500000)⟩⟩, .regular ⟨.polynomial 55,[20, 113, 17, 129, 19, 63, 49],⟨areaIndex (0,2,7),true,(131531/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 104, 22, 126, 129, 13, 90],⟨areaIndex (2,3,7),true,(21319/200000)⟩⟩, .regular ⟨.polynomial 57,[133, 103, 25, 115, 11, 39, 46],⟨areaIndex (1,4,7),true,(12381/100000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 14, 110, 42, 17, 106, 47],⟨areaIndex (4,7,9),true,(173489/1000000)⟩⟩, .regular ⟨.polynomial 59,[38, 136, 4],⟨areaIndex (0,1,9),true,(357613/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[126, 12, 105],⟨areaIndex (1,4,5),true,(42797/125000)⟩⟩, .regular ⟨.polynomial 27,[41, 6, 7],⟨areaIndex (1,8,9),true,(85941/250000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 120, 44],⟨areaIndex (2,3,4),true,(76097/200000)⟩⟩, .regular ⟨.polynomial 28,[6, 46, 10],⟨areaIndex (2,3,8),true,(165351/500000)⟩⟩,
   .regular ⟨.polynomial 29,[121, 14, 109],⟨areaIndex (2,4,5),true,(82267/250000)⟩⟩, .regular ⟨.polynomial 30,[123, 49, 6],⟨areaIndex (2,4,9),true,(207969/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(207969/500000)⟩, ⟨areaIndex (2,4,5),true,(82267/250000)⟩, ⟨areaIndex (2,3,8),true,(165351/500000)⟩,
   ⟨areaIndex (2,3,4),true,(76097/200000)⟩, ⟨areaIndex (1,8,9),true,(85941/250000)⟩, ⟨areaIndex (1,4,5),true,(42797/125000)⟩,
   ⟨areaIndex (0,1,9),true,(357613/1000000)⟩, ⟨areaIndex (4,7,9),true,(173489/1000000)⟩, ⟨areaIndex (1,4,7),true,(12381/100000)⟩,
   ⟨areaIndex (2,3,7),true,(21319/200000)⟩, ⟨areaIndex (0,2,7),true,(131531/1000000)⟩, ⟨areaIndex (1,7,9),true,(53093/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[49, 50, 12],⟨areaIndex (2,8,9),true,(11463/31250)⟩⟩, .regular ⟨.polynomial 32,[116, 14, 110],⟨areaIndex (3,5,7),true,(309433/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[111, 109, 14],⟨areaIndex (5,7,9),true,(302693/1000000)⟩⟩, .regular ⟨.polynomial 34,[31],⟨areaIndex (0,1,3),false,(173207/250000)⟩⟩,
   .regular ⟨.polynomial 35,[34],⟨areaIndex (1,3,4),false,(670803/1000000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,9),false,(167733/250000)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(292031/500000)⟩⟩, .regular ⟨.polynomial 37,[24],⟨areaIndex (2,5,9),false,(889679/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[40],⟨areaIndex (4,5,9),false,(74869/250000)⟩⟩, .support 38 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [121, 49] ⟨areaIndex (4,5,9),true,(15687/125000)⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[115, 60, 153, 20, 159, 12, 47],⟨areaIndex (3,7,8),true,(62689/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[113, 9, 54, 147, 150, 137, 43],⟨areaIndex (2,7,9),true,(75031/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(75031/500000)⟩, ⟨areaIndex (3,7,8),true,(62689/500000)⟩, ⟨areaIndex (4,5,9),true,(15687/125000)⟩,
   ⟨areaIndex (4,5,9),false,(74869/250000)⟩, ⟨areaIndex (2,5,9),false,(889679/1000000)⟩, ⟨areaIndex (2,4,5),false,(292031/500000)⟩,
   ⟨areaIndex (2,4,9),false,(167733/250000)⟩, ⟨areaIndex (1,3,4),false,(670803/1000000)⟩, ⟨areaIndex (0,1,3),false,(173207/250000)⟩,
   ⟨areaIndex (5,7,9),true,(302693/1000000)⟩, ⟨areaIndex (3,5,7),true,(309433/1000000)⟩, ⟨areaIndex (2,8,9),true,(11463/31250)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[113, 123, 30, 144, 152, 136, 26],⟨areaIndex (2,7,8),true,(52409/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[7, 20, 1, 137, 171, 43, 19],⟨areaIndex (0,1,7),true,(182507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 21, 2, 138, 34, 19, 47],⟨areaIndex (1,5,7),true,(48919/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[9, 22, 3, 139, 51, 147, 19],⟨areaIndex (1,7,8),true,(128411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[10, 23, 4, 140, 9, 7],⟨areaIndex (4,5,7),false,(413983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[11, 24, 5, 141, 9, 7],⟨areaIndex (5,7,9),false,(269651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[10, 15, 6, 32, 21, 136, 135],⟨areaIndex (3,4,7),true,(19081/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[11, 126, 18, 35, 22, 137, 136],⟨areaIndex (3,4,8),true,(123051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 129, 130, 131, 50, 175, 6],⟨areaIndex (0,1,8),true,(20771/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 130, 131, 132, 42, 41, 161],⟨areaIndex (1,2,8),true,(6047/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 34, 129, 131, 36, 54],⟨areaIndex (2,5,8),true,(4697/31250)⟩⟩, .regular ⟨.polynomial 40,[7, 132],⟨areaIndex (1,3,5),true,(728261/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(728261/1000000)⟩, ⟨areaIndex (2,5,8),true,(4697/31250)⟩, ⟨areaIndex (1,2,8),true,(6047/62500)⟩,
   ⟨areaIndex (0,1,8),true,(20771/125000)⟩, ⟨areaIndex (3,4,8),true,(123051/1000000)⟩, ⟨areaIndex (3,4,7),true,(19081/100000)⟩,
   ⟨areaIndex (5,7,9),false,(269651/500000)⟩, ⟨areaIndex (4,5,7),false,(413983/1000000)⟩, ⟨areaIndex (1,7,8),true,(128411/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(48919/200000)⟩, ⟨areaIndex (0,1,7),true,(182507/1000000)⟩, ⟨areaIndex (2,7,8),true,(52409/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[8, 133],⟨areaIndex (1,5,9),true,(728261/1000000)⟩⟩, .regular ⟨.polynomial 62,[12, 134],⟨areaIndex (2,3,5),true,(176167/250000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 135],⟨areaIndex (2,5,9),true,(176167/250000)⟩⟩, .regular ⟨.polynomial 44,[6, 173, 159],⟨areaIndex (0,1,4),true,(44021/125000)⟩⟩,
   .regular ⟨.polynomial 46,[177, 174, 8],⟨areaIndex (0,3,4),true,(309051/1000000)⟩⟩, .regular ⟨.polynomial 47,[165, 37, 10],⟨areaIndex (1,3,4),true,(20381/50000)⟩⟩,
   .regular ⟨.polynomial 0,[39, 154, 11],⟨areaIndex (2,3,4),true,(78081/200000)⟩⟩, .regular ⟨.polynomial 48,[154, 8, 142],⟨areaIndex (2,4,5),true,(21019/62500)⟩⟩,
   .regular ⟨.polynomial 49,[156, 20, 39],⟨areaIndex (2,4,9),true,(416551/1000000)⟩⟩, .regular ⟨.polynomial 50,[148, 22, 142],⟨areaIndex (3,5,7),true,(155689/500000)⟩⟩,
   .regular ⟨.polynomial 63,[192, 4, 6, 176, 30],⟨areaIndex (1,2,4),true,(25497/250000)⟩⟩, .regular ⟨.polynomial 64,[193, 11, 190, 177, 31],⟨areaIndex (1,2,5),true,(110239/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(110239/1000000)⟩, ⟨areaIndex (1,2,4),true,(25497/250000)⟩, ⟨areaIndex (3,5,7),true,(155689/500000)⟩,
   ⟨areaIndex (2,4,9),true,(416551/1000000)⟩, ⟨areaIndex (2,4,5),true,(21019/62500)⟩, ⟨areaIndex (2,3,4),true,(78081/200000)⟩,
   ⟨areaIndex (1,3,4),true,(20381/50000)⟩, ⟨areaIndex (0,3,4),true,(309051/1000000)⟩, ⟨areaIndex (0,1,4),true,(44021/125000)⟩,
   ⟨areaIndex (2,5,9),true,(176167/250000)⟩, ⟨areaIndex (2,3,5),true,(176167/250000)⟩, ⟨areaIndex (1,5,9),true,(728261/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[4, 24, 160, 9, 30],⟨areaIndex (2,5,7),true,(86447/500000)⟩⟩, .regular ⟨.polynomial 53,[22, 144, 12, 146, 19],⟨areaIndex (1,5,8),true,(41941/250000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 145, 11, 147, 20],⟨areaIndex (2,5,8),true,(151331/1000000)⟩⟩, .regular ⟨.polynomial 9,[165, 29, 12, 156, 33],⟨areaIndex (3,5,9),true,(115071/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 176, 152, 182, 164, 16, 35],⟨areaIndex (2,5,7),true,(186271/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 173, 150, 11, 156, 49, 142],⟨areaIndex (3,7,8),true,(31891/250000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 182, 15, 178, 168, 27, 97],⟨areaIndex (1,7,9),true,(27283/250000)⟩⟩, .regular ⟨.polynomial 65,[155, 169, 40, 12, 33, 52, 98],⟨areaIndex (4,7,9),true,(86823/500000)⟩⟩,
   .regular ⟨.polynomial 66,[153, 11, 151, 168, 41, 167, 37],⟨areaIndex (7,8,9),true,(129333/1000000)⟩⟩, .regular ⟨.polynomial 56,[9, 159, 18, 181, 184, 11, 145],⟨areaIndex (2,3,7),true,(107619/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 2, 21, 170, 185, 158, 38],⟨areaIndex (1,4,7),true,(126807/1000000)⟩⟩, .regular ⟨.polynomial 58,[16, 44, 165, 35, 15, 161, 102],⟨areaIndex (4,7,9),true,(180159/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(180159/1000000)⟩, ⟨areaIndex (1,4,7),true,(126807/1000000)⟩, ⟨areaIndex (2,3,7),true,(107619/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(129333/1000000)⟩, ⟨areaIndex (4,7,9),true,(86823/500000)⟩, ⟨areaIndex (1,7,9),true,(27283/250000)⟩,
   ⟨areaIndex (3,7,8),true,(31891/250000)⟩, ⟨areaIndex (2,5,7),true,(186271/1000000)⟩, ⟨areaIndex (3,5,9),true,(115071/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(151331/1000000)⟩, ⟨areaIndex (1,5,8),true,(41941/250000)⟩, ⟨areaIndex (2,5,7),true,(86447/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 59,[34, 191, 5],⟨areaIndex (0,1,9),true,(384639/1000000)⟩⟩, .regular ⟨.polynomial 25,[181, 11, 160],⟨areaIndex (1,4,5),true,(88441/250000)⟩⟩,
   .regular ⟨.polynomial 27,[34, 7, 5],⟨areaIndex (1,8,9),true,(91719/250000)⟩⟩, .regular ⟨.polynomial 60,[5, 175, 32],⟨areaIndex (2,3,4),true,(391429/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[175, 13, 163],⟨areaIndex (2,4,5),true,(337331/1000000)⟩⟩, .regular ⟨.polynomial 30,[177, 41, 5],⟨areaIndex (2,4,9),true,(423221/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[41, 42, 9],⟨areaIndex (2,8,9),true,(384213/1000000)⟩⟩, .regular ⟨.polynomial 32,[170, 13, 164],⟨areaIndex (3,5,7),true,(78391/250000)⟩⟩,
   .regular ⟨.polynomial 33,[165, 163, 11],⟨areaIndex (5,7,9),true,(315333/1000000)⟩⟩, .regular ⟨.polynomial 34,[28],⟨areaIndex (0,1,3),false,(690949/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[30],⟨areaIndex (1,3,4),false,(80979/125000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,9),false,(662669/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(662669/1000000)⟩, ⟨areaIndex (1,3,4),false,(80979/125000)⟩, ⟨areaIndex (0,1,3),false,(690949/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(315333/1000000)⟩, ⟨areaIndex (3,5,7),true,(78391/250000)⟩, ⟨areaIndex (2,8,9),true,(384213/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(423221/1000000)⟩, ⟨areaIndex (2,4,5),true,(337331/1000000)⟩, ⟨areaIndex (2,3,4),true,(391429/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(91719/250000)⟩, ⟨areaIndex (1,4,5),true,(88441/250000)⟩, ⟨areaIndex (0,1,9),true,(384639/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(576779/1000000)⟩⟩, .regular ⟨.polynomial 37,[51],⟨areaIndex (2,5,9),false,(109313/125000)⟩⟩,
   .regular ⟨.polynomial 37,[35],⟨areaIndex (4,5,9),false,(73833/250000)⟩⟩, .support 67 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [6, 46] ⟨areaIndex (4,7,9),true,(7509/40000)⟩,
   .support 38 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [176, 46] ⟨areaIndex (4,5,9),true,(131917/1000000)⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[167, 9, 50, 201, 204, 191, 38],⟨areaIndex (2,7,9),true,(150451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[167, 177, 28, 198, 206, 190, 25],⟨areaIndex (2,7,8),true,(107117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[7, 3, 1, 191, 225, 39, 18],⟨areaIndex (0,1,7),true,(19277/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 4, 2, 192, 32, 18, 43],⟨areaIndex (1,5,7),true,(126131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[9, 5, 3, 193, 47, 201, 18],⟨areaIndex (1,7,8),true,(132499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[10, 6, 4, 194, 9, 7],⟨areaIndex (4,5,7),false,(40633/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[11, 7, 5, 195, 9, 6],⟨areaIndex (5,7,9),false,(6541/12500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(6541/12500)⟩, ⟨areaIndex (4,5,7),false,(40633/100000)⟩, ⟨areaIndex (1,7,8),true,(132499/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(126131/500000)⟩, ⟨areaIndex (0,1,7),true,(19277/100000)⟩, ⟨areaIndex (2,7,8),true,(107117/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(150451/1000000)⟩, ⟨areaIndex (4,5,9),true,(131917/1000000)⟩, ⟨areaIndex (4,7,9),true,(7509/40000)⟩,
   ⟨areaIndex (4,5,9),false,(73833/250000)⟩, ⟨areaIndex (2,5,9),false,(109313/125000)⟩, ⟨areaIndex (2,4,5),false,(576779/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[10, 15, 6, 31, 20, 190, 189],⟨areaIndex (3,4,7),true,(200609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[11, 180, 18, 34, 21, 191, 190],⟨areaIndex (3,4,8),true,(1949/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[12, 181, 19, 35, 48, 34],⟨areaIndex (3,5,8),true,(94851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 184, 185, 186, 47, 230, 7],⟨areaIndex (0,1,8),true,(175153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 185, 186, 187, 41, 40, 216],⟨areaIndex (1,2,8),true,(49501/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 32, 184, 186, 36, 50],⟨areaIndex (2,5,8),true,(79171/500000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 187],⟨areaIndex (1,3,5),true,(732349/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 188],⟨areaIndex (1,5,9),true,(732349/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 189],⟨areaIndex (2,3,5),true,(706967/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 190],⟨areaIndex (2,5,9),true,(706967/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 228, 214],⟨areaIndex (0,1,4),true,(361153/1000000)⟩⟩, .regular ⟨.polynomial 46,[232, 229, 9],⟨areaIndex (0,3,4),true,(19421/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(19421/62500)⟩, ⟨areaIndex (0,1,4),true,(361153/1000000)⟩, ⟨areaIndex (2,5,9),true,(706967/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(706967/1000000)⟩, ⟨areaIndex (1,5,9),true,(732349/1000000)⟩, ⟨areaIndex (1,3,5),true,(732349/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(79171/500000)⟩, ⟨areaIndex (1,2,8),true,(49501/500000)⟩, ⟨areaIndex (0,1,8),true,(175153/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(94851/1000000)⟩, ⟨areaIndex (3,4,8),true,(1949/15625)⟩, ⟨areaIndex (3,4,7),true,(200609/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 47,[220, 37, 11],⟨areaIndex (1,3,4),true,(6569/15625)⟩⟩, .regular ⟨.polynomial 0,[39, 209, 12],⟨areaIndex (2,3,4),true,(100307/250000)⟩⟩,
   .regular ⟨.polynomial 48,[209, 8, 197],⟨areaIndex (2,4,5),true,(172171/500000)⟩⟩, .regular ⟨.polynomial 49,[211, 21, 23],⟨areaIndex (2,4,9),true,(53897/125000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 46, 197],⟨areaIndex (3,5,7),true,(63083/200000)⟩⟩, .regular ⟨.polynomial 63,[247, 4, 6, 231, 31],⟨areaIndex (1,2,4),true,(105197/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[248, 11, 245, 232, 32],⟨areaIndex (1,2,5),true,(111089/1000000)⟩⟩, .regular ⟨.polynomial 68,[12, 208, 226, 209, 32],⟨areaIndex (3,5,9),true,(118483/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[23, 199, 12, 201, 20],⟨areaIndex (1,5,8),true,(17499/100000)⟩⟩, .regular ⟨.polynomial 69,[12, 200, 15, 1, 31],⟨areaIndex (3,5,8),true,(24159/250000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 201, 12, 203, 22],⟨areaIndex (2,5,8),true,(127/800)⟩⟩, .regular ⟨.polynomial 11,[8, 231, 207, 237, 219, 16, 36],⟨areaIndex (2,5,7),true,(194617/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(194617/1000000)⟩, ⟨areaIndex (2,5,8),true,(127/800)⟩, ⟨areaIndex (3,5,8),true,(24159/250000)⟩,
   ⟨areaIndex (1,5,8),true,(17499/100000)⟩, ⟨areaIndex (3,5,9),true,(118483/1000000)⟩, ⟨areaIndex (1,2,5),true,(111089/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(105197/1000000)⟩, ⟨areaIndex (3,5,7),true,(63083/200000)⟩, ⟨areaIndex (2,4,9),true,(53897/125000)⟩,
   ⟨areaIndex (2,4,5),true,(172171/500000)⟩, ⟨areaIndex (2,3,4),true,(100307/250000)⟩, ⟨areaIndex (1,3,4),true,(6569/15625)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[7, 228, 205, 11, 2, 49, 197],⟨areaIndex (3,7,8),true,(32829/250000)⟩⟩, .regular ⟨.polynomial 54,[5, 237, 15, 233, 223, 28, 152],⟨areaIndex (1,7,9),true,(13813/125000)⟩⟩,
   .regular ⟨.polynomial 66,[207, 10, 205, 222, 41, 221, 37],⟨areaIndex (7,8,9),true,(67681/500000)⟩⟩, .regular ⟨.polynomial 21,[241, 42, 235, 17, 239, 7, 199],⟨areaIndex (2,3,7),true,(27251/250000)⟩⟩,
   .regular ⟨.polynomial 58,[14, 43, 218, 34, 13, 214, 155],⟨areaIndex (4,7,9),true,(190227/1000000)⟩⟩, .regular ⟨.polynomial 59,[33, 244, 3],⟨areaIndex (0,1,9),true,(198137/500000)⟩⟩,
   .regular ⟨.polynomial 25,[234, 9, 213],⟨areaIndex (1,4,5),true,(36099/100000)⟩⟩, .regular ⟨.polynomial 27,[33, 5, 4],⟨areaIndex (1,8,9),true,(75673/200000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 228, 31],⟨areaIndex (2,3,4),true,(402613/1000000)⟩⟩, .regular ⟨.polynomial 29,[228, 10, 216],⟨areaIndex (2,4,5),true,(1379/4000)⟩⟩,
   .regular ⟨.polynomial 30,[230, 40, 5],⟨areaIndex (2,4,9),true,(216839/500000)⟩⟩, .regular ⟨.polynomial 61,[40, 41, 8],⟨areaIndex (2,8,9),true,(39293/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(39293/100000)⟩, ⟨areaIndex (2,4,9),true,(216839/500000)⟩, ⟨areaIndex (2,4,5),true,(1379/4000)⟩,
   ⟨areaIndex (2,3,4),true,(402613/1000000)⟩, ⟨areaIndex (1,8,9),true,(75673/200000)⟩, ⟨areaIndex (1,4,5),true,(36099/100000)⟩,
   ⟨areaIndex (0,1,9),true,(198137/500000)⟩, ⟨areaIndex (4,7,9),true,(190227/1000000)⟩, ⟨areaIndex (2,3,7),true,(27251/250000)⟩,
   ⟨areaIndex (7,8,9),true,(67681/500000)⟩, ⟨areaIndex (1,7,9),true,(13813/125000)⟩, ⟨areaIndex (3,7,8),true,(32829/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[14, 11, 217],⟨areaIndex (3,5,7),true,(40119/125000)⟩⟩, .regular ⟨.polynomial 33,[218, 216, 10],⟨areaIndex (5,7,9),true,(160681/500000)⟩⟩,
   .regular ⟨.polynomial 34,[26],⟨areaIndex (0,1,3),false,(43079/62500)⟩⟩, .regular ⟨.polynomial 35,[28],⟨areaIndex (1,3,4),false,(638847/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,9),false,(2621/4000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(283161/500000)⟩⟩,
   .regular ⟨.polynomial 37,[49],⟨areaIndex (2,5,9),false,(868083/1000000)⟩⟩, .regular ⟨.polynomial 37,[33],⟨areaIndex (4,5,9),false,(293033/1000000)⟩⟩,
   .support 67 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [6, 45] ⟨areaIndex (4,7,9),true,(96859/500000)⟩, .support 38 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [229, 45] ⟨areaIndex (4,5,9),true,(136287/1000000)⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[220, 9, 49, 254, 257, 244, 36],⟨areaIndex (2,7,9),true,(150667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[220, 230, 26, 251, 259, 243, 23],⟨areaIndex (2,7,8),true,(5419/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(5419/50000)⟩, ⟨areaIndex (2,7,9),true,(150667/1000000)⟩, ⟨areaIndex (4,5,9),true,(136287/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(96859/500000)⟩, ⟨areaIndex (4,5,9),false,(293033/1000000)⟩, ⟨areaIndex (2,5,9),false,(868083/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(283161/500000)⟩, ⟨areaIndex (2,4,9),false,(2621/4000)⟩, ⟨areaIndex (1,3,4),false,(638847/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(43079/62500)⟩, ⟨areaIndex (5,7,9),true,(160681/500000)⟩, ⟨areaIndex (3,5,7),true,(40119/125000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[7, 3, 1, 244, 278, 37, 18],⟨areaIndex (0,1,7),true,(98851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 4, 2, 245, 30, 18, 41],⟨areaIndex (1,5,7),true,(128363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[9, 5, 3, 246, 45, 254, 18],⟨areaIndex (1,7,8),true,(33819/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[10, 6, 4, 247, 9, 7],⟨areaIndex (4,5,7),false,(79463/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[11, 7, 5, 248, 9, 6],⟨areaIndex (5,7,9),false,(513933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[10, 15, 6, 29, 10],⟨areaIndex (2,5,7),false,(198027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[11, 16, 7, 30, 21, 244, 243],⟨areaIndex (3,4,7),true,(207617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[12, 234, 19, 32, 22, 245, 244],⟨areaIndex (3,4,8),true,(126169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 235, 20, 33, 47, 36],⟨areaIndex (3,5,8),true,(48703/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 238, 239, 240, 46, 284, 8],⟨areaIndex (0,1,8),true,(90137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 239, 240, 241, 40, 39, 270],⟨areaIndex (1,2,8),true,(100089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 32, 238, 240, 35, 49],⟨areaIndex (2,5,8),true,(40787/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(40787/250000)⟩, ⟨areaIndex (1,2,8),true,(100089/1000000)⟩, ⟨areaIndex (0,1,8),true,(90137/500000)⟩,
   ⟨areaIndex (3,5,8),true,(48703/500000)⟩, ⟨areaIndex (3,4,8),true,(126169/1000000)⟩, ⟨areaIndex (3,4,7),true,(207617/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(198027/500000)⟩, ⟨areaIndex (5,7,9),false,(513933/1000000)⟩, ⟨areaIndex (4,5,7),false,(79463/200000)⟩,
   ⟨areaIndex (1,7,8),true,(33819/250000)⟩, ⟨areaIndex (1,5,7),true,(128363/500000)⟩, ⟨areaIndex (0,1,7),true,(98851/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[9, 241],⟨areaIndex (1,3,5),true,(367563/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 242],⟨areaIndex (1,5,9),true,(367563/500000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 243],⟨areaIndex (2,3,5),true,(70823/100000)⟩⟩, .regular ⟨.polynomial 42,[15, 244],⟨areaIndex (2,5,9),true,(70823/100000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 282, 268],⟨areaIndex (0,1,4),true,(183137/500000)⟩⟩, .regular ⟨.polynomial 46,[286, 283, 9],⟨areaIndex (0,3,4),true,(312169/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[38, 262, 11],⟨areaIndex (2,3,4),true,(409621/1000000)⟩⟩, .regular ⟨.polynomial 48,[262, 7, 250],⟨areaIndex (2,4,5),true,(87287/250000)⟩⟩,
   .regular ⟨.polynomial 49,[264, 21, 23],⟨areaIndex (2,4,9),true,(87477/200000)⟩⟩, .regular ⟨.polynomial 50,[12, 44, 250],⟨areaIndex (3,5,7),true,(160861/500000)⟩⟩,
   .regular ⟨.polynomial 64,[300, 9, 297, 284, 31],⟨areaIndex (1,2,5),true,(13967/125000)⟩⟩, .regular ⟨.polynomial 70,[0, 267, 283, 3, 17],⟨areaIndex (1,2,4),true,(108223/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(108223/1000000)⟩, ⟨areaIndex (1,2,5),true,(13967/125000)⟩, ⟨areaIndex (3,5,7),true,(160861/500000)⟩,
   ⟨areaIndex (2,4,9),true,(87477/200000)⟩, ⟨areaIndex (2,4,5),true,(87287/250000)⟩, ⟨areaIndex (2,3,4),true,(409621/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(312169/1000000)⟩, ⟨areaIndex (0,1,4),true,(183137/500000)⟩, ⟨areaIndex (2,5,9),true,(70823/100000)⟩,
   ⟨areaIndex (2,3,5),true,(70823/100000)⟩, ⟨areaIndex (1,5,9),true,(367563/500000)⟩, ⟨areaIndex (1,3,5),true,(367563/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 68,[11, 261, 279, 262, 32],⟨areaIndex (3,5,9),true,(60277/500000)⟩⟩, .regular ⟨.polynomial 53,[23, 252, 11, 254, 20],⟨areaIndex (1,5,8),true,(89741/500000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 253, 14, 1, 31],⟨areaIndex (3,5,8),true,(98531/1000000)⟩⟩, .regular ⟨.polynomial 8,[51, 254, 11, 256, 22],⟨areaIndex (2,5,8),true,(10211/62500)⟩⟩,
   .regular ⟨.polynomial 11,[8, 284, 260, 290, 272, 15, 36],⟨areaIndex (2,5,7),true,(99229/500000)⟩⟩, .regular ⟨.polynomial 54,[4, 289, 13, 285, 275, 27, 204],⟨areaIndex (1,7,9),true,(111303/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[8, 273, 259, 11, 3, 274, 36],⟨areaIndex (3,7,8),true,(136279/1000000)⟩⟩, .regular ⟨.polynomial 66,[260, 10, 258, 275, 41, 274, 37],⟨areaIndex (7,8,9),true,(139871/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[294, 42, 288, 16, 292, 7, 252],⟨areaIndex (2,3,7),true,(109899/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 43, 271, 34, 13, 267, 208],⟨areaIndex (4,7,9),true,(196383/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[33, 297, 4],⟨areaIndex (0,1,9),true,(80401/200000)⟩⟩, .regular ⟨.polynomial 25,[287, 9, 266],⟨areaIndex (1,4,5),true,(182741/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(182741/500000)⟩, ⟨areaIndex (0,1,9),true,(80401/200000)⟩, ⟨areaIndex (4,7,9),true,(196383/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(109899/1000000)⟩, ⟨areaIndex (7,8,9),true,(139871/1000000)⟩, ⟨areaIndex (3,7,8),true,(136279/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(111303/1000000)⟩, ⟨areaIndex (2,5,7),true,(99229/500000)⟩, ⟨areaIndex (2,5,8),true,(10211/62500)⟩,
   ⟨areaIndex (3,5,8),true,(98531/1000000)⟩, ⟨areaIndex (1,5,8),true,(89741/500000)⟩, ⟨areaIndex (3,5,9),true,(60277/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[33, 6, 4],⟨areaIndex (1,8,9),true,(7729/20000)⟩⟩, .regular ⟨.polynomial 60,[4, 281, 30],⟨areaIndex (2,3,4),true,(102629/250000)⟩⟩,
   .regular ⟨.polynomial 29,[281, 10, 269],⟨areaIndex (2,4,5),true,(5459/15625)⟩⟩, .regular ⟨.polynomial 30,[283, 40, 5],⟨areaIndex (2,4,9),true,(8801/20000)⟩⟩,
   .regular ⟨.polynomial 61,[40, 41, 8],⟨areaIndex (2,8,9),true,(199459/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 10, 270],⟨areaIndex (3,5,7),true,(32781/100000)⟩⟩,
   .regular ⟨.polynomial 33,[271, 269, 10],⟨areaIndex (5,7,9),true,(325871/1000000)⟩⟩, .regular ⟨.polynomial 34,[25],⟨areaIndex (0,1,3),false,(687831/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[27],⟨areaIndex (1,3,4),false,(316863/500000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,9),false,(10166/15625)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(11199/20000)⟩⟩, .regular ⟨.polynomial 37,[49],⟨areaIndex (2,5,9),false,(863713/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(863713/1000000)⟩, ⟨areaIndex (2,4,5),false,(11199/20000)⟩, ⟨areaIndex (2,4,9),false,(10166/15625)⟩,
   ⟨areaIndex (1,3,4),false,(316863/500000)⟩, ⟨areaIndex (0,1,3),false,(687831/1000000)⟩, ⟨areaIndex (5,7,9),true,(325871/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(32781/100000)⟩, ⟨areaIndex (2,8,9),true,(199459/500000)⟩, ⟨areaIndex (2,4,9),true,(8801/20000)⟩,
   ⟨areaIndex (2,4,5),true,(5459/15625)⟩, ⟨areaIndex (2,3,4),true,(102629/250000)⟩, ⟨areaIndex (1,8,9),true,(7729/20000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[32],⟨areaIndex (4,5,9),false,(29177/100000)⟩⟩, .support 67 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [6, 45] ⟨areaIndex (4,7,9),true,(49827/250000)⟩,
   .support 38 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [282, 45] ⟨areaIndex (4,5,9),true,(34709/250000)⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[273, 9, 49, 307, 310, 297, 35],⟨areaIndex (2,7,9),true,(30157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[273, 283, 26, 304, 312, 296, 23],⟨areaIndex (2,7,8),true,(108961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[7, 3, 1, 297, 331, 36, 18],⟨areaIndex (0,1,7),true,(200501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 4, 2, 298, 31, 18, 40],⟨areaIndex (1,5,7),true,(259649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[9, 5, 3, 299, 44, 307, 18],⟨areaIndex (1,7,8),true,(137117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[10, 6, 4, 300, 9, 7],⟨areaIndex (4,5,7),false,(195923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[11, 7, 5, 301, 9, 6],⟨areaIndex (5,7,9),false,(507909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[10, 15, 6, 29, 10],⟨areaIndex (2,5,7),false,(387057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[11, 16, 7, 30, 21, 297, 296],⟨areaIndex (3,4,7),true,(42559/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(42559/200000)⟩, ⟨areaIndex (2,5,7),false,(387057/1000000)⟩, ⟨areaIndex (5,7,9),false,(507909/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(195923/500000)⟩, ⟨areaIndex (1,7,8),true,(137117/1000000)⟩, ⟨areaIndex (1,5,7),true,(259649/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(200501/1000000)⟩, ⟨areaIndex (2,7,8),true,(108961/1000000)⟩, ⟨areaIndex (2,7,9),true,(30157/200000)⟩,
   ⟨areaIndex (4,5,9),true,(34709/250000)⟩, ⟨areaIndex (4,7,9),true,(49827/250000)⟩, ⟨areaIndex (4,5,9),false,(29177/100000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[12, 287, 19, 32, 22, 298, 297],⟨areaIndex (3,4,8),true,(31797/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 288, 20, 33, 46, 36],⟨areaIndex (3,5,8),true,(99061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 291, 292, 293, 45, 337, 8],⟨areaIndex (0,1,8),true,(45843/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 292, 293, 294, 39, 40, 323],⟨areaIndex (1,2,8),true,(101059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 32, 291, 293, 35, 48],⟨areaIndex (2,5,8),true,(166017/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 294],⟨areaIndex (1,3,5),true,(736967/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 295],⟨areaIndex (1,5,9),true,(736967/1000000)⟩⟩, .regular ⟨.polynomial 62,[14, 296],⟨areaIndex (2,3,5),true,(708811/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 297],⟨areaIndex (2,5,9),true,(708811/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 335, 321],⟨areaIndex (0,1,4),true,(92343/250000)⟩⟩,
   .regular ⟨.polynomial 46,[339, 336, 9],⟨areaIndex (0,3,4),true,(78297/250000)⟩⟩, .regular ⟨.polynomial 0,[38, 315, 11],⟨areaIndex (2,3,4),true,(207847/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(207847/500000)⟩, ⟨areaIndex (0,3,4),true,(78297/250000)⟩, ⟨areaIndex (0,1,4),true,(92343/250000)⟩,
   ⟨areaIndex (2,5,9),true,(708811/1000000)⟩, ⟨areaIndex (2,3,5),true,(708811/1000000)⟩, ⟨areaIndex (1,5,9),true,(736967/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(736967/1000000)⟩, ⟨areaIndex (2,5,8),true,(166017/1000000)⟩, ⟨areaIndex (1,2,8),true,(101059/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(45843/250000)⟩, ⟨areaIndex (3,5,8),true,(99061/1000000)⟩, ⟨areaIndex (3,4,8),true,(31797/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 48,[315, 7, 303],⟨areaIndex (2,4,5),true,(352017/1000000)⟩⟩, .regular ⟨.polynomial 49,[317, 21, 23],⟨areaIndex (2,4,9),true,(443093/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 43, 303],⟨areaIndex (3,5,7),true,(16417/50000)⟩⟩, .regular ⟨.polynomial 64,[353, 9, 350, 337, 31],⟨areaIndex (1,2,5),true,(112217/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[0, 320, 336, 3, 17],⟨areaIndex (1,2,4),true,(111543/1000000)⟩⟩, .regular ⟨.polynomial 68,[11, 314, 332, 315, 32],⟨areaIndex (3,5,9),true,(60899/500000)⟩⟩,
   .regular ⟨.polynomial 53,[23, 305, 11, 307, 20],⟨areaIndex (1,5,8),true,(45621/250000)⟩⟩, .regular ⟨.polynomial 69,[11, 306, 14, 1, 31],⟨areaIndex (3,5,8),true,(24933/250000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 307, 11, 309, 22],⟨areaIndex (2,5,8),true,(41531/250000)⟩⟩, .regular ⟨.polynomial 11,[8, 337, 313, 343, 325, 15, 36],⟨areaIndex (2,5,7),true,(200753/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 342, 13, 338, 328, 27, 257],⟨areaIndex (1,7,9),true,(11179/100000)⟩⟩, .regular ⟨.polynomial 71,[8, 326, 312, 11, 3, 327, 36],⟨areaIndex (3,7,8),true,(140137/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(140137/1000000)⟩, ⟨areaIndex (1,7,9),true,(11179/100000)⟩, ⟨areaIndex (2,5,7),true,(200753/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(41531/250000)⟩, ⟨areaIndex (3,5,8),true,(24933/250000)⟩, ⟨areaIndex (1,5,8),true,(45621/250000)⟩,
   ⟨areaIndex (3,5,9),true,(60899/500000)⟩, ⟨areaIndex (1,2,4),true,(111543/1000000)⟩, ⟨areaIndex (1,2,5),true,(112217/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(16417/50000)⟩, ⟨areaIndex (2,4,9),true,(443093/1000000)⟩, ⟨areaIndex (2,4,5),true,(352017/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 66,[313, 10, 311, 328, 41, 327, 37],⟨areaIndex (7,8,9),true,(3579/25000)⟩⟩, .regular ⟨.polynomial 21,[347, 42, 341, 16, 345, 7, 305],⟨areaIndex (2,3,7),true,(13813/125000)⟩⟩,
   .regular ⟨.polynomial 72,[9, 43, 330, 19, 346, 35, 38],⟨areaIndex (1,4,7),true,(27277/200000)⟩⟩, .regular ⟨.polynomial 58,[15, 44, 325, 35, 14, 321, 262],⟨areaIndex (4,7,9),true,(200907/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[34, 351, 5],⟨areaIndex (0,1,9),true,(405291/1000000)⟩⟩, .regular ⟨.polynomial 73,[358, 354, 9],⟨areaIndex (0,3,5),true,(71433/250000)⟩⟩,
   .regular ⟨.polynomial 74,[346, 3, 30],⟨areaIndex (1,3,4),true,(22109/50000)⟩⟩, .regular ⟨.polynomial 25,[343, 12, 322],⟨areaIndex (1,4,5),true,(92121/250000)⟩⟩,
   .regular ⟨.polynomial 27,[36, 9, 7],⟨areaIndex (1,8,9),true,(392067/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 337, 33],⟨areaIndex (2,3,4),true,(416299/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[337, 13, 325],⟨areaIndex (2,4,5),true,(88031/250000)⟩⟩, .regular ⟨.polynomial 30,[339, 43, 7],⟨areaIndex (2,4,9),true,(111173/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(111173/250000)⟩, ⟨areaIndex (2,4,5),true,(88031/250000)⟩, ⟨areaIndex (2,3,4),true,(416299/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(392067/1000000)⟩, ⟨areaIndex (1,4,5),true,(92121/250000)⟩, ⟨areaIndex (1,3,4),true,(22109/50000)⟩,
   ⟨areaIndex (0,3,5),true,(71433/250000)⟩, ⟨areaIndex (0,1,9),true,(405291/1000000)⟩, ⟨areaIndex (4,7,9),true,(200907/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(27277/200000)⟩, ⟨areaIndex (2,3,7),true,(13813/125000)⟩, ⟨areaIndex (7,8,9),true,(3579/25000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 61,[43, 44, 11],⟨areaIndex (2,8,9),true,(201453/500000)⟩⟩, .regular ⟨.polynomial 32,[17, 13, 326],⟨areaIndex (3,5,7),true,(332869/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[327, 325, 13],⟨areaIndex (5,7,9),true,(8229/25000)⟩⟩, .regular ⟨.polynomial 34,[28],⟨areaIndex (0,1,3),false,(171703/250000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (0,1,4),false,(27891/50000)⟩⟩, .regular ⟨.polynomial 35,[31],⟨areaIndex (1,3,4),false,(157657/250000)⟩⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,9),false,(161969/250000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(138827/250000)⟩⟩,
   .regular ⟨.polynomial 37,[53],⟨areaIndex (2,5,9),false,(215291/250000)⟩⟩, .regular ⟨.polynomial 37,[36],⟨areaIndex (4,5,9),false,(291189/1000000)⟩⟩,
   .support 67 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [7, 49] ⟨areaIndex (4,7,9),true,(203079/1000000)⟩, .support 38 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [339, 49] ⟨areaIndex (4,5,9),true,(140479/1000000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(140479/1000000)⟩, ⟨areaIndex (4,7,9),true,(203079/1000000)⟩, ⟨areaIndex (4,5,9),false,(291189/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(215291/250000)⟩, ⟨areaIndex (2,4,5),false,(138827/250000)⟩, ⟨areaIndex (2,4,9),false,(161969/250000)⟩,
   ⟨areaIndex (1,3,4),false,(157657/250000)⟩, ⟨areaIndex (0,1,4),false,(27891/50000)⟩, ⟨areaIndex (0,1,3),false,(171703/250000)⟩,
   ⟨areaIndex (5,7,9),true,(8229/25000)⟩, ⟨areaIndex (3,5,7),true,(332869/1000000)⟩, ⟨areaIndex (2,8,9),true,(201453/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 360, 374, 45, 8, 6],⟨areaIndex (1,3,8),false,(276919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[331, 11, 54, 365, 368, 355, 40],⟨areaIndex (2,7,9),true,(3771/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 26, 54, 366, 385, 20, 375],⟨areaIndex (0,5,7),true,(28143/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[332, 342, 32, 363, 371, 355, 29],⟨areaIndex (2,7,8),true,(109309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[9, 5, 2, 356, 390, 42, 23],⟨areaIndex (0,1,7),true,(202173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[10, 6, 3, 357, 37, 21, 46],⟨areaIndex (1,5,7),true,(130781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[11, 7, 4, 358, 50, 366, 21],⟨areaIndex (1,7,8),true,(27691/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[12, 8, 5, 359, 11, 9],⟨areaIndex (4,5,7),false,(388107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[13, 9, 6, 360, 11, 8],⟨areaIndex (5,7,9),false,(504343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[12, 18, 7, 35, 12],⟨areaIndex (2,5,7),false,(95291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 19, 8, 36, 24, 356, 355],⟨areaIndex (3,4,7),true,(216573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[14, 346, 22, 38, 25, 357, 356],⟨areaIndex (3,4,8),true,(63957/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(63957/500000)⟩, ⟨areaIndex (3,4,7),true,(216573/1000000)⟩, ⟨areaIndex (2,5,7),false,(95291/250000)⟩,
   ⟨areaIndex (5,7,9),false,(504343/1000000)⟩, ⟨areaIndex (4,5,7),false,(388107/1000000)⟩, ⟨areaIndex (1,7,8),true,(27691/200000)⟩,
   ⟨areaIndex (1,5,7),true,(130781/500000)⟩, ⟨areaIndex (0,1,7),true,(202173/1000000)⟩, ⟨areaIndex (2,7,8),true,(109309/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(28143/200000)⟩, ⟨areaIndex (2,7,9),true,(3771/25000)⟩, ⟨areaIndex (1,3,8),false,(276919/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 347, 23, 39, 52, 42],⟨areaIndex (3,5,8),true,(50021/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 350, 351, 352, 51, 396, 8],⟨areaIndex (0,1,8),true,(92693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 351, 352, 353, 45, 46, 382],⟨areaIndex (1,2,8),true,(3189/31250)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 38, 350, 352, 41, 54],⟨areaIndex (2,5,8),true,(83861/500000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 353],⟨areaIndex (1,3,5),true,(147661/200000)⟩⟩, .regular ⟨.polynomial 41,[10, 354],⟨areaIndex (1,5,9),true,(147661/200000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 355],⟨areaIndex (2,3,5),true,(709159/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 356],⟨areaIndex (2,5,9),true,(709159/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 394, 380],⟨areaIndex (0,1,4),true,(185693/500000)⟩⟩, .regular ⟨.polynomial 46,[398, 395, 9],⟨areaIndex (0,3,4),true,(156957/500000)⟩⟩,
   .regular ⟨.polynomial 0,[44, 374, 11],⟨areaIndex (2,3,4),true,(420077/1000000)⟩⟩, .regular ⟨.polynomial 48,[374, 7, 362],⟨areaIndex (2,4,5),true,(176861/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(176861/500000)⟩, ⟨areaIndex (2,3,4),true,(420077/1000000)⟩, ⟨areaIndex (0,3,4),true,(156957/500000)⟩,
   ⟨areaIndex (0,1,4),true,(185693/500000)⟩, ⟨areaIndex (2,5,9),true,(709159/1000000)⟩, ⟨areaIndex (2,3,5),true,(709159/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(147661/200000)⟩, ⟨areaIndex (1,3,5),true,(147661/200000)⟩, ⟨areaIndex (2,5,8),true,(83861/500000)⟩,
   ⟨areaIndex (1,2,8),true,(3189/31250)⟩, ⟨areaIndex (0,1,8),true,(92693/500000)⟩, ⟨areaIndex (3,5,8),true,(50021/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 49,[376, 22, 25],⟨areaIndex (2,4,9),true,(446919/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 49, 362],⟨areaIndex (3,5,7),true,(333179/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[412, 9, 409, 396, 34],⟨areaIndex (1,2,5),true,(22513/200000)⟩⟩, .regular ⟨.polynomial 70,[0, 379, 395, 3, 17],⟨areaIndex (1,2,4),true,(113769/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[11, 373, 391, 374, 34],⟨areaIndex (3,5,9),true,(61297/500000)⟩⟩, .regular ⟨.polynomial 53,[23, 364, 11, 366, 20],⟨areaIndex (1,5,8),true,(184373/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 365, 14, 1, 33],⟨areaIndex (3,5,8),true,(100461/1000000)⟩⟩, .regular ⟨.polynomial 8,[57, 366, 11, 368, 22],⟨areaIndex (2,5,8),true,(83893/500000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 396, 372, 402, 384, 15, 38],⟨areaIndex (2,5,7),true,(50547/250000)⟩⟩, .regular ⟨.polynomial 54,[4, 401, 13, 397, 387, 27, 316],⟨areaIndex (1,7,9),true,(112103/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[8, 385, 371, 11, 3, 386, 38],⟨areaIndex (3,7,8),true,(5719/40000)⟩⟩, .regular ⟨.polynomial 66,[372, 10, 370, 387, 44, 386, 39],⟨areaIndex (7,8,9),true,(36387/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(36387/250000)⟩, ⟨areaIndex (3,7,8),true,(5719/40000)⟩, ⟨areaIndex (1,7,9),true,(112103/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(50547/250000)⟩, ⟨areaIndex (2,5,8),true,(83893/500000)⟩, ⟨areaIndex (3,5,8),true,(100461/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(184373/1000000)⟩, ⟨areaIndex (3,5,9),true,(61297/500000)⟩, ⟨areaIndex (1,2,4),true,(113769/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(22513/200000)⟩, ⟨areaIndex (3,5,7),true,(333179/1000000)⟩, ⟨areaIndex (2,4,9),true,(446919/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 75,[15, 373, 396, 33, 410, 30, 28],⟨areaIndex (0,1,8),true,(46347/250000)⟩⟩, .regular ⟨.polynomial 21,[407, 46, 401, 17, 405, 8, 365],⟨areaIndex (2,3,7),true,(6933/62500)⟩⟩,
   .regular ⟨.polynomial 72,[10, 47, 390, 20, 406, 38, 41],⟨areaIndex (1,4,7),true,(34597/250000)⟩⟩, .regular ⟨.polynomial 76,[11, 374, 399, 19, 24, 39, 367],⟨areaIndex (2,4,8),true,(93361/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 49, 386, 38, 16, 382, 323],⟨areaIndex (4,7,9),true,(102093/500000)⟩⟩, .regular ⟨.polynomial 77,[4, 415, 401],⟨areaIndex (0,1,4),true,(92847/250000)⟩⟩,
   .regular ⟨.polynomial 59,[37, 413, 8],⟨areaIndex (0,1,9),true,(101819/250000)⟩⟩, .regular ⟨.polynomial 73,[420, 416, 12],⟨areaIndex (0,3,5),true,(286461/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[408, 5, 33],⟨areaIndex (1,3,4),true,(447961/1000000)⟩⟩, .regular ⟨.polynomial 25,[405, 15, 384],⟨areaIndex (1,4,5),true,(370373/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[39, 12, 10],⟨areaIndex (1,8,9),true,(198053/500000)⟩⟩, .regular ⟨.polynomial 60,[9, 399, 36],⟨areaIndex (2,3,4),true,(420501/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(420501/1000000)⟩, ⟨areaIndex (1,8,9),true,(198053/500000)⟩, ⟨areaIndex (1,4,5),true,(370373/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(447961/1000000)⟩, ⟨areaIndex (0,3,5),true,(286461/1000000)⟩, ⟨areaIndex (0,1,9),true,(101819/250000)⟩,
   ⟨areaIndex (0,1,4),true,(92847/250000)⟩, ⟨areaIndex (4,7,9),true,(102093/500000)⟩, ⟨areaIndex (2,4,8),true,(93361/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(34597/250000)⟩, ⟨areaIndex (2,3,7),true,(6933/62500)⟩, ⟨areaIndex (0,1,8),true,(46347/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 29,[8, 16, 387],⟨areaIndex (2,4,5),true,(354147/1000000)⟩⟩, .regular ⟨.polynomial 30,[401, 47, 8],⟨areaIndex (2,4,9),true,(224013/500000)⟩⟩,
   .regular ⟨.polynomial 61,[46, 48, 14],⟨areaIndex (2,8,9),true,(405697/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 16, 388],⟨areaIndex (3,5,7),true,(84109/250000)⟩⟩,
   .regular ⟨.polynomial 33,[389, 387, 16],⟨areaIndex (5,7,9),true,(82887/250000)⟩⟩, .regular ⟨.polynomial 34,[31],⟨areaIndex (0,1,3),false,(343043/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (0,1,4),false,(552039/1000000)⟩⟩, .regular ⟨.polynomial 35,[13],⟨areaIndex (1,3,4),false,(157153/250000)⟩⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,9),false,(645853/1000000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(275987/500000)⟩⟩,
   .regular ⟨.polynomial 37,[58],⟨areaIndex (2,5,9),false,(859521/1000000)⟩⟩, .regular ⟨.polynomial 37,[39],⟨areaIndex (4,5,9),false,(290841/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(290841/1000000)⟩, ⟨areaIndex (2,5,9),false,(859521/1000000)⟩, ⟨areaIndex (2,4,5),false,(275987/500000)⟩,
   ⟨areaIndex (2,4,9),false,(645853/1000000)⟩, ⟨areaIndex (1,3,4),false,(157153/250000)⟩, ⟨areaIndex (0,1,4),false,(552039/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(343043/500000)⟩, ⟨areaIndex (5,7,9),true,(82887/250000)⟩, ⟨areaIndex (3,5,7),true,(84109/250000)⟩,
   ⟨areaIndex (2,8,9),true,(405697/1000000)⟩, ⟨areaIndex (2,4,9),true,(224013/500000)⟩, ⟨areaIndex (2,4,5),true,(354147/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.support 67 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [7, 52] ⟨areaIndex (4,7,9),true,(51441/250000)⟩, .support 38 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [401, 52] ⟨areaIndex (4,5,9),true,(141451/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 422, 436, 25, 8, 6],⟨areaIndex (1,3,8),false,(551203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[393, 11, 57, 427, 430, 417, 43],⟨areaIndex (2,7,9),true,(150873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 29, 57, 428, 447, 20, 437],⟨areaIndex (0,5,7),true,(70797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[394, 404, 35, 425, 433, 417, 32],⟨areaIndex (2,7,8),true,(54763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[9, 5, 2, 418, 452, 24, 23],⟨areaIndex (0,1,7),true,(101643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[10, 6, 3, 419, 40, 21, 49],⟨areaIndex (1,5,7),true,(262893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[11, 7, 4, 420, 53, 428, 21],⟨areaIndex (1,7,8),true,(17441/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[12, 8, 5, 421, 11, 9],⟨areaIndex (4,5,7),false,(38543/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[13, 9, 6, 422, 11, 8],⟨areaIndex (5,7,9),false,(125481/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[12, 18, 7, 38, 12],⟨areaIndex (2,5,7),false,(3771/10000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(3771/10000)⟩, ⟨areaIndex (5,7,9),false,(125481/250000)⟩, ⟨areaIndex (4,5,7),false,(38543/100000)⟩,
   ⟨areaIndex (1,7,8),true,(17441/125000)⟩, ⟨areaIndex (1,5,7),true,(262893/1000000)⟩, ⟨areaIndex (0,1,7),true,(101643/500000)⟩,
   ⟨areaIndex (2,7,8),true,(54763/500000)⟩, ⟨areaIndex (0,5,7),true,(70797/500000)⟩, ⟨areaIndex (2,7,9),true,(150873/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(551203/1000000)⟩, ⟨areaIndex (4,5,9),true,(141451/1000000)⟩, ⟨areaIndex (4,7,9),true,(51441/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 19, 8, 39, 24, 418, 417],⟨areaIndex (3,4,7),true,(3427/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[14, 408, 22, 41, 25, 419, 418],⟨areaIndex (3,4,8),true,(25687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 409, 23, 42, 55, 45],⟨areaIndex (3,5,8),true,(50331/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 412, 413, 414, 33, 458, 8],⟨areaIndex (0,1,8),true,(93391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 413, 414, 415, 48, 49, 444],⟨areaIndex (1,2,8),true,(25683/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 41, 412, 414, 44, 57],⟨areaIndex (2,5,8),true,(8443/50000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 415],⟨areaIndex (1,3,5),true,(369689/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 416],⟨areaIndex (1,5,9),true,(369689/500000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 417],⟨areaIndex (2,3,5),true,(11084/15625)⟩⟩, .regular ⟨.polynomial 42,[15, 418],⟨areaIndex (2,5,9),true,(11084/15625)⟩⟩,
   .regular ⟨.polynomial 44,[6, 456, 442],⟨areaIndex (0,1,4),true,(186391/500000)⟩⟩, .regular ⟨.polynomial 46,[460, 457, 9],⟨areaIndex (0,3,4),true,(62887/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(62887/200000)⟩, ⟨areaIndex (0,1,4),true,(186391/500000)⟩, ⟨areaIndex (2,5,9),true,(11084/15625)⟩,
   ⟨areaIndex (2,3,5),true,(11084/15625)⟩, ⟨areaIndex (1,5,9),true,(369689/500000)⟩, ⟨areaIndex (1,3,5),true,(369689/500000)⟩,
   ⟨areaIndex (2,5,8),true,(8443/50000)⟩, ⟨areaIndex (1,2,8),true,(25683/250000)⟩, ⟨areaIndex (0,1,8),true,(93391/500000)⟩,
   ⟨areaIndex (3,5,8),true,(50331/500000)⟩, ⟨areaIndex (3,4,8),true,(25687/200000)⟩, ⟨areaIndex (3,4,7),true,(3427/15625)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 47,[448, 45, 11],⟨areaIndex (1,3,4),true,(112679/250000)⟩⟩, .regular ⟨.polynomial 0,[47, 437, 12],⟨areaIndex (2,3,4),true,(52907/125000)⟩⟩,
   .regular ⟨.polynomial 48,[46, 8, 425],⟨areaIndex (2,4,5),true,(355221/1000000)⟩⟩, .regular ⟨.polynomial 49,[439, 23, 26],⟨areaIndex (2,4,9),true,(449637/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 53, 425],⟨areaIndex (3,5,7),true,(336637/1000000)⟩⟩, .regular ⟨.polynomial 64,[475, 10, 472, 459, 35],⟨areaIndex (1,2,5),true,(11283/100000)⟩⟩,
   .regular ⟨.polynomial 70,[0, 442, 458, 3, 18],⟨areaIndex (1,2,4),true,(11543/100000)⟩⟩, .regular ⟨.polynomial 68,[12, 436, 454, 437, 35],⟨areaIndex (3,5,9),true,(61573/500000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 452, 466, 7, 37],⟨areaIndex (3,4,8),true,(64451/500000)⟩⟩, .regular ⟨.polynomial 53,[25, 428, 13, 430, 22],⟨areaIndex (1,5,8),true,(185707/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 429, 16, 2, 35],⟨areaIndex (3,5,8),true,(100947/1000000)⟩⟩, .regular ⟨.polynomial 8,[62, 430, 13, 432, 24],⟨areaIndex (2,5,8),true,(1689/10000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1689/10000)⟩, ⟨areaIndex (3,5,8),true,(100947/1000000)⟩, ⟨areaIndex (1,5,8),true,(185707/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64451/500000)⟩, ⟨areaIndex (3,5,9),true,(61573/500000)⟩, ⟨areaIndex (1,2,4),true,(11543/100000)⟩,
   ⟨areaIndex (1,2,5),true,(11283/100000)⟩, ⟨areaIndex (3,5,7),true,(336637/1000000)⟩, ⟨areaIndex (2,4,9),true,(449637/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(355221/1000000)⟩, ⟨areaIndex (2,3,4),true,(52907/125000)⟩, ⟨areaIndex (1,3,4),true,(112679/250000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 78,[463, 4, 16, 450, 37],⟨areaIndex (1,3,9),true,(23331/250000)⟩⟩, .regular ⟨.polynomial 11,[10, 461, 437, 467, 449, 18, 41],⟨areaIndex (2,5,7),true,(203217/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 466, 16, 462, 452, 30, 381],⟨areaIndex (1,7,9),true,(112319/1000000)⟩⟩, .regular ⟨.polynomial 71,[10, 59, 436, 13, 4, 451, 41],⟨areaIndex (3,7,8),true,(145259/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[437, 12, 435, 452, 47, 60, 42],⟨areaIndex (7,8,9),true,(9219/62500)⟩⟩, .regular ⟨.polynomial 75,[18, 438, 461, 36, 475, 33, 31],⟨areaIndex (0,1,8),true,(93773/500000)⟩⟩,
   .regular ⟨.polynomial 21,[472, 49, 466, 20, 470, 10, 430],⟨areaIndex (2,3,7),true,(111229/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 50, 455, 23, 471, 41, 44],⟨areaIndex (1,4,7),true,(139831/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[13, 439, 464, 22, 27, 42, 432],⟨areaIndex (2,4,8),true,(46871/500000)⟩⟩, .regular ⟨.polynomial 58,[19, 52, 451, 41, 18, 447, 388],⟨areaIndex (4,7,9),true,(206611/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[4, 480, 466],⟨areaIndex (0,1,4),true,(186773/500000)⟩⟩, .regular ⟨.polynomial 59,[40, 478, 8],⟨areaIndex (0,1,9),true,(81721/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(81721/200000)⟩, ⟨areaIndex (0,1,4),true,(186773/500000)⟩, ⟨areaIndex (4,7,9),true,(206611/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(46871/500000)⟩, ⟨areaIndex (1,4,7),true,(139831/1000000)⟩, ⟨areaIndex (2,3,7),true,(111229/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(93773/500000)⟩, ⟨areaIndex (7,8,9),true,(9219/62500)⟩, ⟨areaIndex (3,7,8),true,(145259/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(112319/1000000)⟩, ⟨areaIndex (2,5,7),true,(203217/1000000)⟩, ⟨areaIndex (1,3,9),true,(23331/250000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 23,[485, 482, 15],⟨areaIndex (0,3,4),true,(157451/500000)⟩⟩, .regular ⟨.polynomial 73,[486, 482, 14],⟨areaIndex (0,3,5),true,(286947/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[474, 6, 37],⟨areaIndex (1,3,4),true,(452159/1000000)⟩⟩, .regular ⟨.polynomial 25,[471, 17, 450],⟨areaIndex (1,4,5),true,(371707/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[43, 13, 11],⟨areaIndex (1,8,9),true,(399351/1000000)⟩⟩, .regular ⟨.polynomial 60,[10, 465, 40],⟨areaIndex (2,3,4),true,(423557/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 18, 453],⟨areaIndex (2,4,5),true,(177821/500000)⟩⟩, .regular ⟨.polynomial 30,[467, 51, 9],⟨areaIndex (2,4,9),true,(112621/250000)⟩⟩,
   .regular ⟨.polynomial 61,[50, 52, 15],⟨areaIndex (2,8,9),true,(407903/1000000)⟩⟩, .regular ⟨.polynomial 32,[22, 17, 454],⟨areaIndex (3,5,7),true,(169603/500000)⟩⟩,
   .regular ⟨.polynomial 33,[455, 453, 17],⟨areaIndex (5,7,9),true,(5211/15625)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (0,1,3),false,(342549/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(342549/500000)⟩, ⟨areaIndex (5,7,9),true,(5211/15625)⟩, ⟨areaIndex (3,5,7),true,(169603/500000)⟩,
   ⟨areaIndex (2,8,9),true,(407903/1000000)⟩, ⟨areaIndex (2,4,9),true,(112621/250000)⟩, ⟨areaIndex (2,4,5),true,(177821/500000)⟩,
   ⟨areaIndex (2,3,4),true,(423557/1000000)⟩, ⟨areaIndex (1,8,9),true,(399351/1000000)⟩, ⟨areaIndex (1,4,5),true,(371707/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(452159/1000000)⟩, ⟨areaIndex (0,3,5),true,(286947/1000000)⟩, ⟨areaIndex (0,3,4),true,(157451/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 35,[9],⟨areaIndex (0,1,4),false,(547841/1000000)⟩⟩, .regular ⟨.polynomial 35,[14],⟨areaIndex (1,3,4),false,(313227/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,9),false,(322179/500000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(137379/250000)⟩⟩,
   .regular ⟨.polynomial 37,[62],⟨areaIndex (2,5,9),false,(858549/1000000)⟩⟩, .regular ⟨.polynomial 37,[43],⟨areaIndex (4,5,9),false,(4541/15625)⟩⟩,
   .support 67 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [7, 56] ⟨areaIndex (4,7,9),true,(207851/1000000)⟩, .support 38 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [467, 56] ⟨areaIndex (4,5,9),true,(142111/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 488, 502, 26, 8, 6],⟨areaIndex (1,3,8),false,(274361/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 489, 503, 27, 20, 18],⟨areaIndex (3,4,8),true,(65107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[460, 12, 62, 494, 497, 484, 48],⟨areaIndex (2,7,9),true,(150893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 31, 62, 495, 514, 21, 504],⟨areaIndex (0,5,7),true,(35579/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(35579/250000)⟩, ⟨areaIndex (2,7,9),true,(150893/1000000)⟩, ⟨areaIndex (3,4,8),true,(65107/500000)⟩,
   ⟨areaIndex (1,3,8),false,(274361/500000)⟩, ⟨areaIndex (4,5,9),true,(142111/1000000)⟩, ⟨areaIndex (4,7,9),true,(207851/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(4541/15625)⟩, ⟨areaIndex (2,5,9),false,(858549/1000000)⟩, ⟨areaIndex (2,4,5),false,(137379/250000)⟩,
   ⟨areaIndex (2,4,9),false,(322179/500000)⟩, ⟨areaIndex (1,3,4),false,(313227/500000)⟩, ⟨areaIndex (0,1,4),false,(547841/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[461, 471, 38, 492, 500, 484, 34],⟨areaIndex (2,7,8),true,(54841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[10, 6, 2, 485, 519, 26, 25],⟨areaIndex (0,1,7),true,(25531/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[11, 7, 3, 486, 44, 22, 54],⟨areaIndex (1,5,7),true,(131941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[12, 8, 4, 487, 58, 495, 22],⟨areaIndex (1,7,8),true,(70177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[13, 9, 5, 488, 12, 10],⟨areaIndex (4,5,7),false,(383467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[14, 10, 6, 489, 12, 9],⟨areaIndex (5,7,9),false,(100061/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[13, 19, 7, 40, 13],⟨areaIndex (2,5,7),false,(46769/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[14, 20, 8, 41, 25, 485, 484],⟨areaIndex (3,4,7),true,(44281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 475, 23, 44, 59, 48],⟨areaIndex (3,5,8),true,(101067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 478, 479, 480, 34, 524, 7],⟨areaIndex (0,1,8),true,(188019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 479, 480, 481, 51, 52, 510],⟨areaIndex (1,2,8),true,(103249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 42, 478, 480, 45, 61],⟨areaIndex (2,5,8),true,(84819/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(84819/500000)⟩, ⟨areaIndex (1,2,8),true,(103249/1000000)⟩, ⟨areaIndex (0,1,8),true,(188019/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(101067/1000000)⟩, ⟨areaIndex (3,4,7),true,(44281/200000)⟩, ⟨areaIndex (2,5,7),false,(46769/125000)⟩,
   ⟨areaIndex (5,7,9),false,(100061/200000)⟩, ⟨areaIndex (4,5,7),false,(383467/1000000)⟩, ⟨areaIndex (1,7,8),true,(70177/500000)⟩,
   ⟨areaIndex (1,5,7),true,(131941/500000)⟩, ⟨areaIndex (0,1,7),true,(25531/125000)⟩, ⟨areaIndex (2,7,8),true,(54841/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 40,[8, 481],⟨areaIndex (1,3,5),true,(185051/250000)⟩⟩, .regular ⟨.polynomial 41,[9, 482],⟨areaIndex (1,5,9),true,(185051/250000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 483],⟨areaIndex (2,3,5),true,(177383/250000)⟩⟩, .regular ⟨.polynomial 42,[14, 484],⟨areaIndex (2,5,9),true,(177383/250000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 522, 508],⟨areaIndex (0,1,4),true,(374019/1000000)⟩⟩, .regular ⟨.polynomial 46,[526, 523, 19],⟨areaIndex (0,3,4),true,(158107/500000)⟩⟩,
   .regular ⟨.polynomial 47,[514, 46, 10],⟨areaIndex (1,3,4),true,(113559/250000)⟩⟩, .regular ⟨.polynomial 0,[48, 503, 11],⟨areaIndex (2,3,4),true,(212817/500000)⟩⟩,
   .regular ⟨.polynomial 48,[47, 8, 491],⟨areaIndex (2,4,5),true,(17819/50000)⟩⟩, .regular ⟨.polynomial 49,[505, 22, 26],⟨areaIndex (2,4,9),true,(14117/31250)⟩⟩,
   .regular ⟨.polynomial 50,[13, 54, 491],⟨areaIndex (3,5,7),true,(169663/500000)⟩⟩, .regular ⟨.polynomial 64,[541, 10, 538, 525, 35],⟨areaIndex (1,2,5),true,(7069/62500)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(7069/62500)⟩, ⟨areaIndex (3,5,7),true,(169663/500000)⟩, ⟨areaIndex (2,4,9),true,(14117/31250)⟩,
   ⟨areaIndex (2,4,5),true,(17819/50000)⟩, ⟨areaIndex (2,3,4),true,(212817/500000)⟩, ⟨areaIndex (1,3,4),true,(113559/250000)⟩,
   ⟨areaIndex (0,3,4),true,(158107/500000)⟩, ⟨areaIndex (0,1,4),true,(374019/1000000)⟩, ⟨areaIndex (2,5,9),true,(177383/250000)⟩,
   ⟨areaIndex (2,3,5),true,(177383/250000)⟩, ⟨areaIndex (1,5,9),true,(185051/250000)⟩, ⟨areaIndex (1,3,5),true,(185051/250000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 70,[0, 508, 524, 3, 17],⟨areaIndex (1,2,4),true,(23339/200000)⟩⟩, .regular ⟨.polynomial 68,[12, 502, 60, 503, 35],⟨areaIndex (3,5,9),true,(123741/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 518, 532, 7, 37],⟨areaIndex (3,4,8),true,(130789/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 494, 13, 496, 21],⟨areaIndex (1,5,8),true,(93323/500000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 495, 16, 2, 35],⟨areaIndex (3,5,8),true,(101307/1000000)⟩⟩, .regular ⟨.polynomial 8,[63, 496, 13, 498, 23],⟨areaIndex (2,5,8),true,(169667/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[529, 4, 16, 516, 37],⟨areaIndex (1,3,9),true,(5849/62500)⟩⟩, .regular ⟨.polynomial 11,[10, 527, 503, 533, 515, 18, 41],⟨areaIndex (2,5,7),true,(204211/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 532, 16, 528, 518, 29, 447],⟨areaIndex (1,7,9),true,(112497/1000000)⟩⟩, .regular ⟨.polynomial 71,[10, 60, 502, 13, 4, 517, 41],⟨areaIndex (3,7,8),true,(29413/200000)⟩⟩,
   .regular ⟨.polynomial 66,[503, 12, 501, 518, 47, 61, 42],⟨areaIndex (7,8,9),true,(37271/250000)⟩⟩, .regular ⟨.polynomial 75,[18, 504, 527, 35, 541, 32, 30],⟨areaIndex (0,1,8),true,(189221/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(189221/1000000)⟩, ⟨areaIndex (7,8,9),true,(37271/250000)⟩, ⟨areaIndex (3,7,8),true,(29413/200000)⟩,
   ⟨areaIndex (1,7,9),true,(112497/1000000)⟩, ⟨areaIndex (2,5,7),true,(204211/1000000)⟩, ⟨areaIndex (1,3,9),true,(5849/62500)⟩,
   ⟨areaIndex (2,5,8),true,(169667/1000000)⟩, ⟨areaIndex (3,5,8),true,(101307/1000000)⟩, ⟨areaIndex (1,5,8),true,(93323/500000)⟩,
   ⟨areaIndex (3,4,8),true,(130789/1000000)⟩, ⟨areaIndex (3,5,9),true,(123741/1000000)⟩, ⟨areaIndex (1,2,4),true,(23339/200000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 21,[538, 49, 532, 20, 536, 10, 496],⟨areaIndex (2,3,7),true,(1742/15625)⟩⟩, .regular ⟨.polynomial 72,[12, 50, 521, 23, 537, 41, 44],⟨areaIndex (1,4,7),true,(17613/125000)⟩⟩,
   .regular ⟨.polynomial 76,[13, 505, 530, 22, 27, 42, 498],⟨areaIndex (2,4,8),true,(94023/1000000)⟩⟩, .regular ⟨.polynomial 58,[19, 52, 517, 40, 18, 513, 454],⟨areaIndex (4,7,9),true,(208519/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[4, 546, 532],⟨areaIndex (0,1,4),true,(375221/1000000)⟩⟩, .regular ⟨.polynomial 23,[550, 547, 14],⟨areaIndex (0,3,4),true,(316789/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[551, 547, 13],⟨areaIndex (0,3,5),true,(287307/1000000)⟩⟩, .regular ⟨.polynomial 74,[539, 5, 35],⟨areaIndex (1,3,4),true,(455309/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[536, 16, 515],⟨areaIndex (1,4,5),true,(186323/500000)⟩⟩, .regular ⟨.polynomial 27,[41, 12, 10],⟨areaIndex (1,8,9),true,(80387/200000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 530, 38],⟨areaIndex (2,3,4),true,(425893/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 17, 518],⟨areaIndex (2,4,5),true,(35669/100000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(35669/100000)⟩, ⟨areaIndex (2,3,4),true,(425893/1000000)⟩, ⟨areaIndex (1,8,9),true,(80387/200000)⟩,
   ⟨areaIndex (1,4,5),true,(186323/500000)⟩, ⟨areaIndex (1,3,4),true,(455309/1000000)⟩, ⟨areaIndex (0,3,5),true,(287307/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(316789/1000000)⟩, ⟨areaIndex (0,1,4),true,(375221/1000000)⟩, ⟨areaIndex (4,7,9),true,(208519/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(94023/1000000)⟩, ⟨areaIndex (1,4,7),true,(17613/125000)⟩, ⟨areaIndex (2,3,7),true,(1742/15625)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 30,[532, 49, 8],⟨areaIndex (2,4,9),true,(113103/250000)⟩⟩, .regular ⟨.polynomial 61,[48, 50, 14],⟨areaIndex (2,8,9),true,(409659/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 16, 519],⟨areaIndex (3,5,7),true,(85343/250000)⟩⟩, .regular ⟨.polynomial 33,[520, 518, 16],⟨areaIndex (5,7,9),true,(83771/250000)⟩⟩,
   .regular ⟨.polynomial 34,[10],⟨areaIndex (0,1,3),false,(683211/1000000)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (0,1,4),false,(544691/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13],⟨areaIndex (1,3,4),false,(624779/1000000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,9),false,(64331/100000)⟩⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(136897/250000)⟩⟩, .regular ⟨.polynomial 37,[61],⟨areaIndex (2,5,9),false,(857889/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[42],⟨areaIndex (4,5,9),false,(72617/250000)⟩⟩, .support 67 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [7, 54] ⟨areaIndex (4,7,9),true,(209479/1000000)⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(209479/1000000)⟩, ⟨areaIndex (4,5,9),false,(72617/250000)⟩, ⟨areaIndex (2,5,9),false,(857889/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(136897/250000)⟩, ⟨areaIndex (2,4,9),false,(64331/100000)⟩, ⟨areaIndex (1,3,4),false,(624779/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(544691/1000000)⟩, ⟨areaIndex (0,1,3),false,(683211/1000000)⟩, ⟨areaIndex (5,7,9),true,(83771/250000)⟩,
   ⟨areaIndex (3,5,7),true,(85343/250000)⟩, ⟨areaIndex (2,8,9),true,(409659/1000000)⟩, ⟨areaIndex (2,4,9),true,(113103/250000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.support 38 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [532, 54] ⟨areaIndex (4,5,9),true,(142553/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 553, 567, 25, 8, 6],⟨areaIndex (1,3,8),false,(273131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[524, 11, 59, 558, 561, 548, 46],⟨areaIndex (2,7,9),true,(37727/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 29, 59, 559, 578, 20, 568],⟨areaIndex (0,5,7),true,(35731/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[525, 535, 36, 556, 564, 548, 32],⟨areaIndex (2,7,8),true,(13729/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[9, 5, 2, 549, 41, 20, 51],⟨areaIndex (1,5,7),true,(66161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[10, 6, 3, 550, 55, 558, 20],⟨areaIndex (1,7,8),true,(70499/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[11, 7, 4, 551, 10, 8],⟨areaIndex (4,5,7),false,(76393/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[12, 8, 5, 552, 10, 7],⟨areaIndex (5,7,9),false,(99837/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[11, 17, 6, 37, 11],⟨areaIndex (2,5,7),false,(371897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[12, 18, 7, 38, 23, 548, 547],⟨areaIndex (3,4,7),true,(8921/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 538, 21, 41, 56, 45],⟨areaIndex (3,5,8),true,(101389/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(101389/1000000)⟩, ⟨areaIndex (3,4,7),true,(8921/40000)⟩, ⟨areaIndex (2,5,7),false,(371897/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(99837/200000)⟩, ⟨areaIndex (4,5,7),false,(76393/200000)⟩, ⟨areaIndex (1,7,8),true,(70499/500000)⟩,
   ⟨areaIndex (1,5,7),true,(66161/250000)⟩, ⟨areaIndex (2,7,8),true,(13729/125000)⟩, ⟨areaIndex (0,5,7),true,(35731/250000)⟩,
   ⟨areaIndex (2,7,9),true,(37727/250000)⟩, ⟨areaIndex (1,3,8),false,(273131/500000)⟩, ⟨areaIndex (4,5,9),true,(142553/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 541, 542, 543, 47, 48, 572],⟨areaIndex (1,2,8),true,(6479/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 38, 540, 542, 41, 57],⟨areaIndex (2,5,8),true,(170233/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 543],⟨areaIndex (1,3,5),true,(46303/62500)⟩⟩, .regular ⟨.polynomial 41,[8, 544],⟨areaIndex (1,5,9),true,(46303/62500)⟩⟩,
   .regular ⟨.polynomial 62,[11, 545],⟨areaIndex (2,3,5),true,(354841/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 546],⟨areaIndex (2,5,9),true,(354841/500000)⟩⟩,
   .regular ⟨.polynomial 79,[40, 45, 18],⟨areaIndex (1,4,9),true,(2893/6250)⟩⟩, .regular ⟨.polynomial 0,[42, 563, 8],⟨areaIndex (2,3,4),true,(427513/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[41, 6, 551],⟨areaIndex (2,4,5),true,(44657/125000)⟩⟩, .regular ⟨.polynomial 49,[565, 18, 21],⟨areaIndex (2,4,9),true,(453387/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 48, 551],⟨areaIndex (3,5,7),true,(170727/500000)⟩⟩, .regular ⟨.polynomial 64,[601, 8, 598, 585, 30],⟨areaIndex (1,2,5),true,(3547/31250)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(3547/31250)⟩, ⟨areaIndex (3,5,7),true,(170727/500000)⟩, ⟨areaIndex (2,4,9),true,(453387/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(44657/125000)⟩, ⟨areaIndex (2,3,4),true,(427513/1000000)⟩, ⟨areaIndex (1,4,9),true,(2893/6250)⟩,
   ⟨areaIndex (2,5,9),true,(354841/500000)⟩, ⟨areaIndex (2,3,5),true,(354841/500000)⟩, ⟨areaIndex (1,5,9),true,(46303/62500)⟩,
   ⟨areaIndex (1,3,5),true,(46303/62500)⟩, ⟨areaIndex (2,5,8),true,(170233/1000000)⟩, ⟨areaIndex (1,2,8),true,(6479/62500)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 70,[0, 568, 584, 3, 14],⟨areaIndex (1,2,4),true,(58861/500000)⟩⟩, .regular ⟨.polynomial 68,[10, 562, 54, 563, 30],⟨areaIndex (3,5,9),true,(124207/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 553, 10, 555, 17],⟨areaIndex (1,5,8),true,(93663/500000)⟩⟩, .regular ⟨.polynomial 69,[10, 554, 13, 1, 29],⟨areaIndex (3,5,8),true,(5079/50000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 555, 10, 557, 19],⟨areaIndex (2,5,8),true,(170261/1000000)⟩⟩, .regular ⟨.polynomial 78,[588, 3, 13, 575, 31],⟨areaIndex (1,3,9),true,(5861/62500)⟩⟩,
   .regular ⟨.polynomial 80,[567, 54, 11, 599, 0, 596, 35],⟨areaIndex (0,8,9),true,(4441/40000)⟩⟩, .regular ⟨.polynomial 71,[8, 52, 560, 11, 3, 575, 34],⟨areaIndex (3,7,8),true,(148487/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[561, 10, 559, 576, 40, 53, 35],⟨areaIndex (7,8,9),true,(150331/1000000)⟩⟩, .regular ⟨.polynomial 75,[52, 562, 585, 29, 599, 27, 25],⟨areaIndex (0,1,8),true,(190591/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[9, 42, 578, 18, 594, 33, 36],⟨areaIndex (1,4,7),true,(70873/500000)⟩⟩, .regular ⟨.polynomial 76,[10, 562, 587, 17, 22, 34, 555],⟨areaIndex (2,4,8),true,(94243/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(94243/1000000)⟩, ⟨areaIndex (1,4,7),true,(70873/500000)⟩, ⟨areaIndex (0,1,8),true,(190591/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(150331/1000000)⟩, ⟨areaIndex (3,7,8),true,(148487/1000000)⟩, ⟨areaIndex (0,8,9),true,(4441/40000)⟩,
   ⟨areaIndex (1,3,9),true,(5861/62500)⟩, ⟨areaIndex (2,5,8),true,(170261/1000000)⟩, ⟨areaIndex (3,5,8),true,(5079/50000)⟩,
   ⟨areaIndex (1,5,8),true,(93663/500000)⟩, ⟨areaIndex (3,5,9),true,(124207/1000000)⟩, ⟨areaIndex (1,2,4),true,(58861/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 58,[16, 44, 574, 33, 15, 570, 511],⟨areaIndex (4,7,9),true,(105023/500000)⟩⟩, .regular ⟨.polynomial 77,[3, 603, 589],⟨areaIndex (0,1,4),true,(376591/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[603, 7, 565],⟨areaIndex (0,5,9),true,(11881/40000)⟩⟩, .regular ⟨.polynomial 25,[591, 12, 570],⟨areaIndex (1,4,5),true,(186663/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 11, 571],⟨areaIndex (2,4,5),true,(5586/15625)⟩⟩, .regular ⟨.polynomial 30,[585, 38, 4],⟨areaIndex (2,4,9),true,(226977/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 10, 571],⟨areaIndex (3,5,7),true,(343067/1000000)⟩⟩, .regular ⟨.polynomial 33,[572, 570, 10],⟨areaIndex (5,7,9),true,(336331/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (1,3,4),false,(623409/1000000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,4,9),false,(10039/15625)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (2,4,5),false,(273023/500000)⟩⟩, .regular ⟨.polynomial 37,[46],⟨areaIndex (2,5,9),false,(857447/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(857447/1000000)⟩, ⟨areaIndex (2,4,5),false,(273023/500000)⟩, ⟨areaIndex (2,4,9),false,(10039/15625)⟩,
   ⟨areaIndex (1,3,4),false,(623409/1000000)⟩, ⟨areaIndex (5,7,9),true,(336331/1000000)⟩, ⟨areaIndex (3,5,7),true,(343067/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(226977/500000)⟩, ⟨areaIndex (2,4,5),true,(5586/15625)⟩, ⟨areaIndex (1,4,5),true,(186663/500000)⟩,
   ⟨areaIndex (0,5,9),true,(11881/40000)⟩, ⟨areaIndex (0,1,4),true,(376591/1000000)⟩, ⟨areaIndex (4,7,9),true,(105023/500000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 37,[30],⟨areaIndex (4,5,9),false,(145159/500000)⟩⟩, .support 67 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [5, 41] ⟨areaIndex (4,7,9),true,(3293/15625)⟩,
   .support 38 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [582, 41] ⟨areaIndex (4,5,9),true,(71429/500000)⟩, .regular ⟨.polynomial 39,[34],⟨areaIndex (3,4,5),false,(145159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[7, 41, 17, 608, 7],⟨areaIndex (3,4,7),false,(388663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[575, 10, 47, 609, 612, 599, 35],⟨areaIndex (2,7,9),true,(75461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[8, 4, 0, 598, 30, 14, 38],⟨areaIndex (1,5,7),true,(132671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[9, 5, 1, 599, 8, 6],⟨areaIndex (4,5,7),false,(95191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[10, 6, 2, 600, 8, 5],⟨areaIndex (5,7,9),false,(498363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[1, 586, 587, 588, 5, 4],⟨areaIndex (3,4,8),false,(134857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[1, 25, 585, 587, 3, 42],⟨areaIndex (1,5,8),true,(93883/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(93883/500000)⟩, ⟨areaIndex (3,4,8),false,(134857/500000)⟩, ⟨areaIndex (5,7,9),false,(498363/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(95191/250000)⟩, ⟨areaIndex (1,5,7),true,(132671/500000)⟩, ⟨areaIndex (2,7,9),true,(75461/500000)⟩,
   ⟨areaIndex (3,4,7),false,(388663/1000000)⟩, ⟨areaIndex (3,4,5),false,(145159/500000)⟩, ⟨areaIndex (4,5,9),true,(71429/500000)⟩,
   ⟨areaIndex (4,7,9),true,(3293/15625)⟩, ⟨areaIndex (4,5,9),false,(145159/500000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(11881/40000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(186663/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93883/500000)⟩, ⟨areaIndex (1,5,9),true,(46303/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(273023/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(354841/500000)⟩,
   ⟨areaIndex (3,4,8),false,(134857/500000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(336331/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(150331/1000000)⟩]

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
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpppppStage1
