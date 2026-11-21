module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((126811/1000000),(16503/25000)), ((213/2000),(201211/500000)), ((227081/500000),(419937/500000)), ((303299/500000),(907/1000)), ((213/2000),(52029/62500)), ((303299/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((413177/1000000),(419937/500000)), ((176349/1000000),(320187/500000)), ((213/2000),(154877/250000)), ((67727/250000),(843667/1000000)), ((813611/1000000),(1)), ((326231/1000000),(5893/8000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(3521540333/4000000000)⟩, ⟨areaIndex (2,5,7),false,(169136384147/250000000000)⟩, ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(15551209/16000000)⟩, ⟨areaIndex (1,4,9),false,(1787/2000)⟩, ⟨areaIndex (1,4,7),false,(366687/500000)⟩,
   ⟨areaIndex (1,3,5),false,(1980191/2000000)⟩, ⟨areaIndex (1,2,5),false,(366687/500000)⟩, ⟨areaIndex (1,2,4),false,(366687/500000)⟩,
   ⟨areaIndex (1,2,3),false,(332585109/500000000)⟩, ⟨areaIndex (0,3,5),false,(873189/1000000)⟩, ⟨areaIndex (0,3,4),false,(1644183369/2000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(2710837791/3125000000)⟩, ⟨areaIndex (0,1,3),false,(2373343573/3125000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303299/500000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(172356011747/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(213/2000)⟩, ⟨areaIndex (0,1,3),true,(355816631/2000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (3521540333/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (169136384147/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478881467/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (15551209/16000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (1787/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (366687/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1980191/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (366687/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (366687/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (332585109/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (873189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (1644183369/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2710837791/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (2373343573/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303299/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (172356011747/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (355816631/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 8 1 2 3 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 3 0 5 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,3,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,5,7,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms12 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,3,4) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,3,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,5,7) 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (0,5,9) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (1,2,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,4,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 8 2 3 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 0 3 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 5 0 3 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 32, 26],⟨areaIndex (3,5,7),false,(585763/1000000)⟩⟩, .regular ⟨.polynomial 1,[60, 39, 57, 42, 15],⟨areaIndex (1,2,5),true,(27111/250000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 28, 54, 34, 4],⟨areaIndex (0,2,7),true,(54723/500000)⟩⟩, .regular ⟨.polynomial 3,[35, 27, 33, 29, 5],⟨areaIndex (2,7,9),true,(94479/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 36, 41, 37, 13],⟨areaIndex (3,5,7),true,(181841/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 23, 42, 24, 4],⟨areaIndex (1,3,9),true,(111073/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 21, 31, 1, 7],⟨areaIndex (3,5,8),true,(24079/200000)⟩⟩, .regular ⟨.polynomial 7,[48, 52, 40, 61, 5, 57, 13],⟨areaIndex (0,2,8),true,(5079/50000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 38, 51, 41, 52, 40, 21],⟨areaIndex (5,7,9),true,(5369/40000)⟩⟩, .regular ⟨.polynomial 9,[59, 54, 2],⟨areaIndex (0,3,5),true,(61279/200000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 6, 1],⟨areaIndex (2,5,7),false,(325841/500000)⟩⟩, .support 11 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [57, 0] ⟨areaIndex (0,2,5),true,(25317/250000)⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(25317/250000)⟩, ⟨areaIndex (2,5,7),false,(325841/500000)⟩, ⟨areaIndex (0,3,5),true,(61279/200000)⟩,
   ⟨areaIndex (5,7,9),true,(5369/40000)⟩, ⟨areaIndex (0,2,8),true,(5079/50000)⟩, ⟨areaIndex (3,5,8),true,(24079/200000)⟩,
   ⟨areaIndex (1,3,9),true,(111073/1000000)⟩, ⟨areaIndex (3,5,7),true,(181841/1000000)⟩, ⟨areaIndex (2,7,9),true,(94479/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(54723/500000)⟩, ⟨areaIndex (1,2,5),true,(27111/250000)⟩, ⟨areaIndex (3,5,7),false,(585763/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 13,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 14,[43],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[27, 11, 58, 12, 66, 49, 35],⟨areaIndex (3,4,7),true,(71623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[28, 12, 59, 13, 6, 49, 35],⟨areaIndex (3,5,7),true,(50647/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[29, 13, 60, 14, 67, 48, 34],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[29, 39, 65, 68, 77, 59, 58],⟨areaIndex (1,2,8),true,(67541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[30, 40, 66, 69, 74, 56, 55],⟨areaIndex (1,7,8),true,(114041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[30, 13, 65, 70, 63, 38, 11],⟨areaIndex (7,8,9),true,(9739/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[30, 53, 58, 60, 75, 13, 71],⟨areaIndex (0,7,8),true,(94199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,9, true⟩,[30, 49, 57, 3, 16, 52, 42],⟨areaIndex (3,8,9),true,(95291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[28, 39, 3, 58, 79, 71, 69],⟨areaIndex (0,5,8),true,(58293/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(58293/500000)⟩, ⟨areaIndex (3,8,9),true,(95291/1000000)⟩, ⟨areaIndex (0,7,8),true,(94199/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(9739/100000)⟩, ⟨areaIndex (1,7,8),true,(114041/1000000)⟩, ⟨areaIndex (1,2,8),true,(67541/500000)⟩,
   ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,5,7),true,(50647/250000)⟩, ⟨areaIndex (3,4,7),true,(71623/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 7, 50, 56, 83, 82, 80],⟨areaIndex (0,1,7),true,(59559/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[11, 8, 51, 57, 78, 13],⟨areaIndex (0,2,7),true,(116419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[12, 9, 52, 58, 67, 13],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[13, 10, 53, 59, 13],⟨areaIndex (2,5,7),false,(152853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 11, 54, 60, 14],⟨areaIndex (3,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 22, 54, 60, 88, 87, 85],⟨areaIndex (0,1,8),true,(50853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 45, 53, 55, 64, 52, 14],⟨areaIndex (3,4,8),true,(64467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 46, 54, 56, 64, 14],⟨areaIndex (3,5,8),true,(136377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 47, 55, 57, 56, 23],⟨areaIndex (5,8,9),true,(62989/500000)⟩⟩, .regular ⟨.polynomial 15,[15, 48],⟨areaIndex (2,3,5),true,(28711/40000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 13],⟨areaIndex (2,5,9),true,(17431/25000)⟩⟩, .regular ⟨.polynomial 17,[85, 82, 4],⟨areaIndex (0,3,4),true,(157467/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(157467/500000)⟩, ⟨areaIndex (2,5,9),true,(17431/25000)⟩, ⟨areaIndex (2,3,5),true,(28711/40000)⟩,
   ⟨areaIndex (5,8,9),true,(62989/500000)⟩, ⟨areaIndex (3,5,8),true,(136377/1000000)⟩, ⟨areaIndex (3,4,8),true,(64467/500000)⟩,
   ⟨areaIndex (0,1,8),true,(50853/500000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (2,5,7),false,(152853/250000)⟩,
   ⟨areaIndex (1,2,7),true,(114429/1000000)⟩, ⟨areaIndex (0,2,7),true,(116419/1000000)⟩, ⟨areaIndex (0,1,7),true,(59559/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 18,[86, 12, 4],⟨areaIndex (0,3,5),true,(345963/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 15, 52],⟨areaIndex (0,5,7),true,(60757/200000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 80, 5],⟨areaIndex (0,5,9),true,(83891/250000)⟩⟩, .regular ⟨.polynomial 21,[12, 76, 71],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[75, 20, 56],⟨areaIndex (1,4,7),true,(300041/1000000)⟩⟩, .regular ⟨.polynomial 23,[73, 69, 25],⟨areaIndex (2,3,4),true,(164623/500000)⟩⟩,
   .regular ⟨.polynomial 24,[74, 65, 24],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 25,[3, 69, 30, 75, 29],⟨areaIndex (1,2,7),true,(121021/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[76, 9, 74, 70, 30],⟨areaIndex (2,7,9),true,(100099/1000000)⟩⟩, .regular ⟨.polynomial 5,[83, 63, 82, 64, 16],⟨areaIndex (1,3,9),true,(30403/250000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 66, 76, 68, 31],⟨areaIndex (3,5,9),true,(104579/1000000)⟩⟩, .regular ⟨.polynomial 27,[103, 13, 10, 34, 53],⟨areaIndex (0,2,5),true,(16491/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(16491/100000)⟩, ⟨areaIndex (3,5,9),true,(104579/1000000)⟩, ⟨areaIndex (1,3,9),true,(30403/250000)⟩,
   ⟨areaIndex (2,7,9),true,(100099/1000000)⟩, ⟨areaIndex (1,2,7),true,(121021/1000000)⟩, ⟨areaIndex (2,3,8),true,(12157/40000)⟩,
   ⟨areaIndex (2,3,4),true,(164623/500000)⟩, ⟨areaIndex (1,4,7),true,(300041/1000000)⟩, ⟨areaIndex (1,2,3),true,(300429/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(83891/250000)⟩, ⟨areaIndex (0,5,7),true,(60757/200000)⟩, ⟨areaIndex (0,3,5),true,(345963/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[35, 16, 86, 73, 34],⟨areaIndex (1,5,8),true,(26037/250000)⟩⟩, .regular ⟨.polynomial 6,[15, 64, 74, 32, 21],⟨areaIndex (3,5,8),true,(139993/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 26, 16, 20, 37, 100, 56],⟨areaIndex (0,2,8),true,(27063/200000)⟩⟩, .regular ⟨.polynomial 29,[4, 0, 16, 101, 81, 27, 37],⟨areaIndex (0,8,9),true,(12381/125000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 82, 95, 18, 13, 84, 65],⟨areaIndex (5,7,9),true,(29099/200000)⟩⟩, .regular ⟨.polynomial 9,[103, 29, 3],⟨areaIndex (0,3,5),true,(349579/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 91, 86],⟨areaIndex (1,2,3),true,(307021/1000000)⟩⟩, .regular ⟨.polynomial 12,[0],⟨areaIndex (1,2,5),true,(307021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, false⟩,[68, 11, 99, 30, 113, 64, 60],⟨areaIndex (1,4,7),false,(11372/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[69, 12, 100, 31, 113, 64, 60],⟨areaIndex (1,5,7),false,(786377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[70, 13, 101, 32, 22, 16, 78],⟨areaIndex (3,4,7),true,(39167/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[71, 14, 102, 33, 5, 25, 12],⟨areaIndex (3,5,7),true,(27761/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(27761/125000)⟩, ⟨areaIndex (3,4,7),true,(39167/250000)⟩, ⟨areaIndex (1,5,7),false,(786377/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(11372/15625)⟩, ⟨areaIndex (1,2,5),true,(307021/1000000)⟩, ⟨areaIndex (1,2,3),true,(307021/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(349579/1000000)⟩, ⟨areaIndex (5,7,9),true,(29099/200000)⟩, ⟨areaIndex (0,8,9),true,(12381/125000)⟩,
   ⟨areaIndex (0,2,8),true,(27063/200000)⟩, ⟨areaIndex (3,5,8),true,(139993/1000000)⟩, ⟨areaIndex (1,5,8),true,(26037/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[72, 15, 103, 34, 110, 17, 37],⟨areaIndex (3,7,8),true,(121649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[72, 30, 108, 111, 36, 98, 20],⟨areaIndex (1,7,8),true,(120517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[72, 12, 38, 112, 105, 80, 9],⟨areaIndex (7,8,9),true,(98591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[72, 95, 100, 19, 33, 12, 113],⟨areaIndex (0,7,8),true,(100133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 80, 2, 99, 120, 112, 26],⟨areaIndex (0,5,8),true,(59967/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 80, 3, 16, 19, 18, 83],⟨areaIndex (3,8,9),true,(49079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[52, 6, 92, 98, 119, 18],⟨areaIndex (0,2,7),true,(24589/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[53, 7, 93, 99, 12, 11],⟨areaIndex (1,2,7),true,(62961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[54, 8, 94, 100, 54],⟨areaIndex (2,5,7),false,(73989/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 84, 92, 94, 27, 91, 10],⟨areaIndex (3,4,8),true,(140121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 85, 93, 95, 36, 10],⟨areaIndex (3,5,8),true,(147669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 86, 94, 96, 36, 18],⟨areaIndex (5,8,9),true,(16551/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(16551/125000)⟩, ⟨areaIndex (3,5,8),true,(147669/1000000)⟩, ⟨areaIndex (3,4,8),true,(140121/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(73989/125000)⟩, ⟨areaIndex (1,2,7),true,(62961/500000)⟩, ⟨areaIndex (0,2,7),true,(24589/200000)⟩,
   ⟨areaIndex (3,8,9),true,(49079/500000)⟩, ⟨areaIndex (0,5,8),true,(59967/500000)⟩, ⟨areaIndex (0,7,8),true,(100133/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(98591/1000000)⟩, ⟨areaIndex (1,7,8),true,(120517/1000000)⟩, ⟨areaIndex (3,7,8),true,(121649/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[11, 87],⟨areaIndex (2,3,5),true,(721499/1000000)⟩⟩, .regular ⟨.polynomial 16,[88, 10],⟨areaIndex (2,5,9),true,(698441/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[124, 121, 4],⟨areaIndex (0,3,4),true,(326121/1000000)⟩⟩, .regular ⟨.polynomial 18,[125, 10, 4],⟨areaIndex (0,3,5),true,(360603/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 12, 91],⟨areaIndex (0,5,7),true,(313067/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 25, 5],⟨areaIndex (0,5,9),true,(35139/100000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 115, 110],⟨areaIndex (1,2,3),true,(155961/500000)⟩⟩, .regular ⟨.polynomial 23,[111, 107, 20],⟨areaIndex (2,3,4),true,(85667/250000)⟩⟩,
   .regular ⟨.polynomial 24,[112, 103, 19],⟨areaIndex (2,3,8),true,(307649/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 107, 25, 113, 67],⟨areaIndex (1,2,7),true,(12743/100000)⟩⟩,
   .regular ⟨.polynomial 3,[114, 8, 112, 108, 68],⟨areaIndex (2,7,9),true,(50111/500000)⟩⟩, .regular ⟨.polynomial 5,[121, 101, 120, 36, 54],⟨areaIndex (1,3,9),true,(989/8000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(989/8000)⟩, ⟨areaIndex (2,7,9),true,(50111/500000)⟩, ⟨areaIndex (1,2,7),true,(12743/100000)⟩,
   ⟨areaIndex (2,3,8),true,(307649/1000000)⟩, ⟨areaIndex (2,3,4),true,(85667/250000)⟩, ⟨areaIndex (1,2,3),true,(155961/500000)⟩,
   ⟨areaIndex (0,5,9),true,(35139/100000)⟩, ⟨areaIndex (0,5,7),true,(313067/1000000)⟩, ⟨areaIndex (0,3,5),true,(360603/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(326121/1000000)⟩, ⟨areaIndex (2,5,9),true,(698441/1000000)⟩, ⟨areaIndex (2,3,5),true,(721499/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[11, 104, 114, 106, 69],⟨areaIndex (3,5,9),true,(5253/50000)⟩⟩, .regular ⟨.polynomial 27,[141, 12, 9, 29, 91],⟨areaIndex (0,2,5),true,(17959/100000)⟩⟩,
   .regular ⟨.polynomial 28,[30, 15, 124, 111, 72],⟨areaIndex (1,5,8),true,(14023/125000)⟩⟩, .regular ⟨.polynomial 6,[14, 102, 112, 27, 18],⟨areaIndex (3,5,8),true,(74127/500000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 23, 15, 58, 32, 138, 94],⟨areaIndex (0,2,8),true,(140737/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 119, 132, 16, 11, 121, 102],⟨areaIndex (5,7,9),true,(74293/500000)⟩⟩,
   .regular ⟨.polynomial 31,[140, 16, 24, 4, 139, 115, 76],⟨areaIndex (0,8,9),true,(50293/500000)⟩⟩, .regular ⟨.polynomial 9,[141, 26, 3],⟨areaIndex (0,3,5),true,(90297/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 129, 124],⟨areaIndex (1,2,3),true,(31343/100000)⟩⟩, .regular ⟨.polynomial 32,[6, 31, 108],⟨areaIndex (1,5,7),true,(325701/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(31343/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, false⟩,[107, 12, 138, 28, 152, 103, 99],⟨areaIndex (1,4,7),false,(727631/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(727631/1000000)⟩, ⟨areaIndex (1,2,5),true,(31343/100000)⟩, ⟨areaIndex (1,5,7),true,(325701/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(31343/100000)⟩, ⟨areaIndex (0,3,5),true,(90297/250000)⟩, ⟨areaIndex (0,8,9),true,(50293/500000)⟩,
   ⟨areaIndex (5,7,9),true,(74293/500000)⟩, ⟨areaIndex (0,2,8),true,(140737/1000000)⟩, ⟨areaIndex (3,5,8),true,(74127/500000)⟩,
   ⟨areaIndex (1,5,8),true,(14023/125000)⟩, ⟨areaIndex (0,2,5),true,(17959/100000)⟩, ⟨areaIndex (3,5,9),true,(5253/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[108, 13, 139, 29, 152, 103, 99],⟨areaIndex (1,5,7),false,(786189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[109, 14, 140, 30, 22, 17, 117],⟨areaIndex (3,4,7),true,(80061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[110, 15, 141, 31, 6, 25, 13],⟨areaIndex (3,5,7),true,(112327/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[111, 16, 142, 32, 149, 18, 33],⟨areaIndex (3,7,8),true,(122677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[110, 12, 35, 150, 75, 137, 6],⟨areaIndex (1,7,8),true,(61109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[111, 13, 36, 151, 144, 119, 11],⟨areaIndex (7,8,9),true,(2473/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[111, 134, 139, 20, 72, 13, 152],⟨areaIndex (0,7,8),true,(100891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 119, 2, 138, 159, 151, 26],⟨areaIndex (0,5,8),true,(121127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 119, 3, 17, 20, 19, 122],⟨areaIndex (3,8,9),true,(98497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[91, 6, 131, 137, 158, 19],⟨areaIndex (0,2,7),true,(2489/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[92, 7, 132, 138, 13, 11],⟨areaIndex (1,2,7),true,(128551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[93, 8, 133, 139, 93],⟨areaIndex (2,5,7),false,(294673/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(294673/500000)⟩, ⟨areaIndex (1,2,7),true,(128551/1000000)⟩, ⟨areaIndex (0,2,7),true,(2489/20000)⟩,
   ⟨areaIndex (3,8,9),true,(98497/1000000)⟩, ⟨areaIndex (0,5,8),true,(121127/1000000)⟩, ⟨areaIndex (0,7,8),true,(100891/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(2473/25000)⟩, ⟨areaIndex (1,7,8),true,(61109/500000)⟩, ⟨areaIndex (3,7,8),true,(122677/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(112327/500000)⟩, ⟨areaIndex (3,4,7),true,(80061/500000)⟩, ⟨areaIndex (1,5,7),false,(786189/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 123, 131, 133, 28, 130, 10],⟨areaIndex (3,4,8),true,(14299/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 124, 132, 134, 36, 10],⟨areaIndex (3,5,8),true,(18663/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 125, 133, 135, 36, 20],⟨areaIndex (5,8,9),true,(66831/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 126],⟨areaIndex (2,3,5),true,(722527/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[127, 10],⟨areaIndex (2,5,9),true,(69877/100000)⟩⟩, .regular ⟨.polynomial 17,[163, 160, 4],⟨areaIndex (0,3,4),true,(32899/100000)⟩⟩,
   .regular ⟨.polynomial 18,[164, 10, 4],⟨areaIndex (0,3,5),true,(363431/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 12, 130],⟨areaIndex (0,5,7),true,(157509/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 25, 5],⟨areaIndex (0,5,9),true,(2843/8000)⟩⟩, .regular ⟨.polynomial 21,[10, 154, 149],⟨areaIndex (1,2,3),true,(314551/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[150, 146, 20],⟨areaIndex (2,3,4),true,(173061/500000)⟩⟩, .regular ⟨.polynomial 24,[151, 142, 19],⟨areaIndex (2,3,8),true,(308677/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(308677/1000000)⟩, ⟨areaIndex (2,3,4),true,(173061/500000)⟩, ⟨areaIndex (1,2,3),true,(314551/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(2843/8000)⟩, ⟨areaIndex (0,5,7),true,(157509/500000)⟩, ⟨areaIndex (0,3,5),true,(363431/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(32899/100000)⟩, ⟨areaIndex (2,5,9),true,(69877/100000)⟩, ⟨areaIndex (2,3,5),true,(722527/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(66831/500000)⟩, ⟨areaIndex (3,5,8),true,(18663/125000)⟩, ⟨areaIndex (3,4,8),true,(14299/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[2, 146, 25, 152, 106],⟨areaIndex (1,2,7),true,(2014/15625)⟩⟩, .regular ⟨.polynomial 3,[153, 8, 151, 147, 107],⟨areaIndex (2,7,9),true,(3133/31250)⟩⟩,
   .regular ⟨.polynomial 5,[160, 140, 159, 37, 93],⟨areaIndex (1,3,9),true,(30927/250000)⟩⟩, .regular ⟨.polynomial 26,[11, 143, 153, 145, 108],⟨areaIndex (3,5,9),true,(13149/125000)⟩⟩,
   .regular ⟨.polynomial 27,[180, 12, 9, 29, 130],⟨areaIndex (0,2,5),true,(45729/250000)⟩⟩, .regular ⟨.polynomial 28,[30, 15, 163, 150, 111],⟨areaIndex (1,5,8),true,(1778/15625)⟩⟩,
   .regular ⟨.polynomial 6,[14, 141, 151, 27, 18],⟨areaIndex (3,5,8),true,(149467/1000000)⟩⟩, .regular ⟨.polynomial 7,[9, 23, 15, 97, 32, 177, 133],⟨areaIndex (0,2,8),true,(71071/500000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 158, 171, 16, 11, 160, 141],⟨areaIndex (5,7,9),true,(37333/250000)⟩⟩, .regular ⟨.polynomial 33,[147, 4, 172, 17, 178, 155, 129],⟨areaIndex (0,3,7),true,(125119/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[180, 17, 25, 5, 179, 155, 116],⟨areaIndex (0,8,9),true,(12631/125000)⟩⟩, .regular ⟨.polynomial 9,[181, 27, 4],⟨areaIndex (0,3,5),true,(181797/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(181797/500000)⟩, ⟨areaIndex (0,8,9),true,(12631/125000)⟩, ⟨areaIndex (0,3,7),true,(125119/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(37333/250000)⟩, ⟨areaIndex (0,2,8),true,(71071/500000)⟩, ⟨areaIndex (3,5,8),true,(149467/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(1778/15625)⟩, ⟨areaIndex (0,2,5),true,(45729/250000)⟩, ⟨areaIndex (3,5,9),true,(13149/125000)⟩,
   ⟨areaIndex (1,3,9),true,(30927/250000)⟩, ⟨areaIndex (2,7,9),true,(3133/31250)⟩, ⟨areaIndex (1,2,7),true,(2014/15625)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[11, 169, 164],⟨areaIndex (1,2,3),true,(19681/62500)⟩⟩, .regular ⟨.polynomial 32,[7, 32, 148],⟨areaIndex (1,5,7),true,(32901/100000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(19681/62500)⟩⟩, .regular ⟨.polynomial 13,[23],⟨areaIndex (3,4,5),false,(277473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, false⟩,[148, 14, 179, 30, 193, 144, 140],⟨areaIndex (1,4,7),false,(363791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[149, 15, 180, 31, 193, 144, 140],⟨areaIndex (1,5,7),false,(786137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[150, 16, 181, 32, 24, 19, 158],⟨areaIndex (3,4,7),true,(161011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[151, 17, 182, 33, 7, 27, 15],⟨areaIndex (3,5,7),true,(225247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[152, 18, 183, 34, 190, 20, 35],⟨areaIndex (3,7,8),true,(122887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[151, 14, 37, 191, 116, 178, 7],⟨areaIndex (1,7,8),true,(122607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[152, 15, 38, 192, 185, 160, 13],⟨areaIndex (7,8,9),true,(98999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[152, 175, 180, 22, 113, 15, 193],⟨areaIndex (0,7,8),true,(101087/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(101087/1000000)⟩, ⟨areaIndex (7,8,9),true,(98999/1000000)⟩, ⟨areaIndex (1,7,8),true,(122607/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122887/1000000)⟩, ⟨areaIndex (3,5,7),true,(225247/1000000)⟩, ⟨areaIndex (3,4,7),true,(161011/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(786137/1000000)⟩, ⟨areaIndex (1,4,7),false,(363791/500000)⟩, ⟨areaIndex (3,4,5),false,(277473/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(19681/62500)⟩, ⟨areaIndex (1,5,7),true,(32901/100000)⟩, ⟨areaIndex (1,2,3),true,(19681/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 160, 2, 179, 200, 192, 28],⟨areaIndex (0,5,8),true,(60689/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 160, 3, 19, 22, 21, 163],⟨areaIndex (3,8,9),true,(49267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[132, 6, 172, 178, 199, 21],⟨areaIndex (0,2,7),true,(124791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[133, 7, 173, 179, 14, 12],⟨areaIndex (1,2,7),true,(2018/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[134, 8, 174, 180, 134],⟨areaIndex (2,5,7),false,(588753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[135, 9, 175, 181, 134, 13],⟨areaIndex (3,4,7),false,(226869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 165, 173, 175, 31, 172, 11],⟨areaIndex (3,4,8),true,(71863/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 166, 174, 176, 39, 11],⟨areaIndex (3,5,8),true,(149711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 167, 175, 177, 39, 23],⟨areaIndex (5,8,9),true,(133967/1000000)⟩⟩, .regular ⟨.polynomial 15,[12, 168],⟨areaIndex (2,3,5),true,(722737/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[169, 11],⟨areaIndex (2,5,9),true,(698849/1000000)⟩⟩, .regular ⟨.polynomial 17,[205, 202, 4],⟨areaIndex (0,3,4),true,(164863/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(164863/500000)⟩, ⟨areaIndex (2,5,9),true,(698849/1000000)⟩, ⟨areaIndex (2,3,5),true,(722737/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(133967/1000000)⟩, ⟨areaIndex (3,5,8),true,(149711/1000000)⟩, ⟨areaIndex (3,4,8),true,(71863/500000)⟩,
   ⟨areaIndex (3,4,7),false,(226869/500000)⟩, ⟨areaIndex (2,5,7),false,(588753/1000000)⟩, ⟨areaIndex (1,2,7),true,(2018/15625)⟩,
   ⟨areaIndex (0,2,7),true,(124791/1000000)⟩, ⟨areaIndex (3,8,9),true,(49267/500000)⟩, ⟨areaIndex (0,5,8),true,(60689/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[206, 11, 4],⟨areaIndex (0,3,5),true,(364089/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 13, 172],⟨areaIndex (0,5,7),true,(63093/200000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 27, 5],⟨areaIndex (0,5,9),true,(356393/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 196, 191],⟨areaIndex (1,2,3),true,(19697/62500)⟩⟩,
   .regular ⟨.polynomial 23,[192, 188, 21],⟨areaIndex (2,3,4),true,(347011/1000000)⟩⟩, .regular ⟨.polynomial 24,[193, 184, 20],⟨areaIndex (2,3,8),true,(308887/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 188, 27, 194, 148],⟨areaIndex (1,2,7),true,(129231/1000000)⟩⟩, .regular ⟨.polynomial 3,[195, 8, 193, 189, 149],⟨areaIndex (2,7,9),true,(12533/125000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 182, 34, 184, 14],⟨areaIndex (0,3,9),true,(46613/500000)⟩⟩, .regular ⟨.polynomial 5,[203, 183, 202, 41, 136],⟨areaIndex (1,3,9),true,(123731/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 186, 196, 188, 151],⟨areaIndex (3,5,9),true,(105219/1000000)⟩⟩, .regular ⟨.polynomial 27,[223, 13, 10, 32, 173],⟨areaIndex (0,2,5),true,(45921/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(45921/250000)⟩, ⟨areaIndex (3,5,9),true,(105219/1000000)⟩, ⟨areaIndex (1,3,9),true,(123731/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(46613/500000)⟩, ⟨areaIndex (2,7,9),true,(12533/125000)⟩, ⟨areaIndex (1,2,7),true,(129231/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(308887/1000000)⟩, ⟨areaIndex (2,3,4),true,(347011/1000000)⟩, ⟨areaIndex (1,2,3),true,(19697/62500)⟩,
   ⟨areaIndex (0,5,9),true,(356393/1000000)⟩, ⟨areaIndex (0,5,7),true,(63093/200000)⟩, ⟨areaIndex (0,3,5),true,(364089/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[33, 16, 206, 193, 154],⟨areaIndex (1,5,8),true,(4567/40000)⟩⟩, .regular ⟨.polynomial 6,[15, 184, 194, 29, 20],⟨areaIndex (3,5,8),true,(9359/62500)⟩⟩,
   .regular ⟨.polynomial 7,[10, 25, 16, 140, 35, 220, 176],⟨areaIndex (0,2,8),true,(28491/200000)⟩⟩, .regular ⟨.polynomial 8,[13, 201, 214, 17, 12, 203, 184],⟨areaIndex (5,7,9),true,(18689/125000)⟩⟩,
   .regular ⟨.polynomial 33,[190, 4, 215, 18, 7, 198, 172],⟨areaIndex (0,3,7),true,(62647/500000)⟩⟩, .regular ⟨.polynomial 31,[223, 18, 27, 5, 8, 198, 159],⟨areaIndex (0,8,9),true,(10117/100000)⟩⟩,
   .regular ⟨.polynomial 9,[224, 29, 4],⟨areaIndex (0,3,5),true,(182061/500000)⟩⟩, .regular ⟨.polynomial 30,[12, 212, 207],⟨areaIndex (1,2,3),true,(315231/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 34, 191],⟨areaIndex (1,5,7),true,(164891/500000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(315231/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24],⟨areaIndex (3,4,5),false,(277263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, false⟩,[191, 15, 222, 32, 236, 187, 183],⟨areaIndex (1,4,7),false,(72757/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(72757/100000)⟩, ⟨areaIndex (3,4,5),false,(277263/1000000)⟩, ⟨areaIndex (1,2,5),true,(315231/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(164891/500000)⟩, ⟨areaIndex (1,2,3),true,(315231/1000000)⟩, ⟨areaIndex (0,3,5),true,(182061/500000)⟩,
   ⟨areaIndex (0,8,9),true,(10117/100000)⟩, ⟨areaIndex (0,3,7),true,(62647/500000)⟩, ⟨areaIndex (5,7,9),true,(18689/125000)⟩,
   ⟨areaIndex (0,2,8),true,(28491/200000)⟩, ⟨areaIndex (3,5,8),true,(9359/62500)⟩, ⟨areaIndex (1,5,8),true,(4567/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[192, 16, 223, 33, 236, 187, 183],⟨areaIndex (1,5,7),false,(196531/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[193, 17, 224, 34, 25, 20, 201],⟨areaIndex (3,4,7),true,(161239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[194, 18, 225, 35, 7, 28, 15],⟨areaIndex (3,5,7),true,(112687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[195, 19, 226, 36, 233, 21, 37],⟨areaIndex (3,7,8),true,(4917/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[194, 14, 39, 234, 159, 221, 7],⟨areaIndex (1,7,8),true,(122697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[195, 15, 40, 235, 228, 203, 13],⟨areaIndex (7,8,9),true,(49509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[195, 218, 223, 23, 156, 15, 236],⟨areaIndex (0,7,8),true,(101131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 203, 2, 222, 243, 235, 29],⟨areaIndex (0,5,8),true,(30359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 203, 3, 19, 22, 21, 206],⟨areaIndex (3,8,9),true,(49271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[175, 6, 215, 221, 242, 21],⟨areaIndex (0,2,7),true,(12487/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[176, 7, 216, 222, 14, 12],⟨areaIndex (1,2,7),true,(129289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[177, 8, 217, 223, 177],⟨areaIndex (2,5,7),false,(294313/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(294313/500000)⟩, ⟨areaIndex (1,2,7),true,(129289/1000000)⟩, ⟨areaIndex (0,2,7),true,(12487/100000)⟩,
   ⟨areaIndex (3,8,9),true,(49271/500000)⟩, ⟨areaIndex (0,5,8),true,(30359/250000)⟩, ⟨areaIndex (0,7,8),true,(101131/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(49509/500000)⟩, ⟨areaIndex (1,7,8),true,(122697/1000000)⟩, ⟨areaIndex (3,7,8),true,(4917/40000)⟩,
   ⟨areaIndex (3,5,7),true,(112687/500000)⟩, ⟨areaIndex (3,4,7),true,(161239/1000000)⟩, ⟨areaIndex (1,5,7),false,(196531/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[178, 9, 218, 224, 177, 13],⟨areaIndex (3,4,7),false,(453717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 208, 216, 218, 32, 215, 11],⟨areaIndex (3,4,8),true,(143913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 209, 217, 219, 40, 11],⟨areaIndex (3,5,8),true,(37449/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 210, 218, 220, 40, 23],⟨areaIndex (5,8,9),true,(33509/250000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 211],⟨areaIndex (2,3,5),true,(28911/40000)⟩⟩, .regular ⟨.polynomial 16,[212, 11],⟨areaIndex (2,5,9),true,(174717/250000)⟩⟩,
   .regular ⟨.polynomial 17,[248, 245, 4],⟨areaIndex (0,3,4),true,(329913/1000000)⟩⟩, .regular ⟨.polynomial 18,[249, 11, 4],⟨areaIndex (0,3,5),true,(45529/125000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 13, 215],⟨areaIndex (0,5,7),true,(315567/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 27, 5],⟨areaIndex (0,5,9),true,(178321/500000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 239, 234],⟨areaIndex (1,2,3),true,(315289/1000000)⟩⟩, .regular ⟨.polynomial 23,[235, 231, 21],⟨areaIndex (2,3,4),true,(347239/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(347239/1000000)⟩, ⟨areaIndex (1,2,3),true,(315289/1000000)⟩, ⟨areaIndex (0,5,9),true,(178321/500000)⟩,
   ⟨areaIndex (0,5,7),true,(315567/1000000)⟩, ⟨areaIndex (0,3,5),true,(45529/125000)⟩, ⟨areaIndex (0,3,4),true,(329913/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(174717/250000)⟩, ⟨areaIndex (2,3,5),true,(28911/40000)⟩, ⟨areaIndex (5,8,9),true,(33509/250000)⟩,
   ⟨areaIndex (3,5,8),true,(37449/250000)⟩, ⟨areaIndex (3,4,8),true,(143913/1000000)⟩, ⟨areaIndex (3,4,7),false,(453717/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[236, 227, 20],⟨areaIndex (2,3,8),true,(12357/40000)⟩⟩, .regular ⟨.polynomial 25,[2, 231, 27, 237, 191],⟨areaIndex (1,2,7),true,(129307/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[238, 8, 236, 232, 192],⟨areaIndex (2,7,9),true,(50133/500000)⟩⟩, .regular ⟨.polynomial 34,[8, 225, 34, 227, 14],⟨areaIndex (0,3,9),true,(18661/200000)⟩⟩,
   .regular ⟨.polynomial 5,[246, 226, 245, 41, 179],⟨areaIndex (1,3,9),true,(15467/125000)⟩⟩, .regular ⟨.polynomial 26,[12, 229, 239, 231, 194],⟨areaIndex (3,5,9),true,(13153/125000)⟩⟩,
   .regular ⟨.polynomial 27,[266, 13, 10, 32, 216],⟨areaIndex (0,2,5),true,(11491/62500)⟩⟩, .regular ⟨.polynomial 28,[33, 16, 249, 236, 197],⟨areaIndex (1,5,8),true,(5713/50000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 227, 237, 29, 20],⟨areaIndex (3,5,8),true,(74901/500000)⟩⟩, .regular ⟨.polynomial 7,[10, 25, 16, 183, 35, 263, 219],⟨areaIndex (0,2,8),true,(71263/500000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 244, 257, 17, 12, 246, 227],⟨areaIndex (5,7,9),true,(74777/500000)⟩⟩, .regular ⟨.polynomial 33,[233, 4, 258, 18, 7, 241, 215],⟨areaIndex (0,3,7),true,(125341/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(125341/1000000)⟩, ⟨areaIndex (5,7,9),true,(74777/500000)⟩, ⟨areaIndex (0,2,8),true,(71263/500000)⟩,
   ⟨areaIndex (3,5,8),true,(74901/500000)⟩, ⟨areaIndex (1,5,8),true,(5713/50000)⟩, ⟨areaIndex (0,2,5),true,(11491/62500)⟩,
   ⟨areaIndex (3,5,9),true,(13153/125000)⟩, ⟨areaIndex (1,3,9),true,(15467/125000)⟩, ⟨areaIndex (0,3,9),true,(18661/200000)⟩,
   ⟨areaIndex (2,7,9),true,(50133/500000)⟩, ⟨areaIndex (1,2,7),true,(129307/1000000)⟩, ⟨areaIndex (2,3,8),true,(12357/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[266, 18, 27, 5, 8, 241, 202],⟨areaIndex (0,8,9),true,(101201/1000000)⟩⟩, .regular ⟨.polynomial 9,[267, 29, 4],⟨areaIndex (0,3,5),true,(182119/500000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 255, 250],⟨areaIndex (1,2,3),true,(315307/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 34, 234],⟨areaIndex (1,5,7),true,(329957/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(315307/1000000)⟩⟩, .regular ⟨.polynomial 13,[24],⟨areaIndex (3,4,5),false,(11089/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, false⟩,[234, 15, 265, 32, 279, 230, 226],⟨areaIndex (1,4,7),false,(727567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[235, 16, 266, 33, 279, 230, 226],⟨areaIndex (1,5,7),false,(786121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[236, 17, 267, 34, 25, 20, 244],⟨areaIndex (3,4,7),true,(161297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[237, 18, 268, 35, 7, 28, 15],⟨areaIndex (3,5,7),true,(1127/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[238, 19, 269, 36, 276, 21, 37],⟨areaIndex (3,7,8),true,(30733/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[237, 14, 39, 277, 202, 264, 7],⟨areaIndex (1,7,8),true,(61359/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(61359/500000)⟩, ⟨areaIndex (3,7,8),true,(30733/250000)⟩, ⟨areaIndex (3,5,7),true,(1127/5000)⟩,
   ⟨areaIndex (3,4,7),true,(161297/1000000)⟩, ⟨areaIndex (1,5,7),false,(786121/1000000)⟩, ⟨areaIndex (1,4,7),false,(727567/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(11089/40000)⟩, ⟨areaIndex (1,2,5),true,(315307/1000000)⟩, ⟨areaIndex (1,5,7),true,(329957/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(315307/1000000)⟩, ⟨areaIndex (0,3,5),true,(182119/500000)⟩, ⟨areaIndex (0,8,9),true,(101201/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[238, 15, 40, 278, 271, 246, 13],⟨areaIndex (7,8,9),true,(99023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[238, 261, 266, 23, 199, 15, 279],⟨areaIndex (0,7,8),true,(101141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 246, 2, 265, 286, 278, 29],⟨areaIndex (0,5,8),true,(121449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 246, 3, 19, 22, 21, 249],⟨areaIndex (3,8,9),true,(6159/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[218, 6, 258, 264, 285, 21],⟨areaIndex (0,2,7),true,(124887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[219, 7, 259, 265, 14, 12],⟨areaIndex (1,2,7),true,(129321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[220, 8, 260, 266, 220],⟨areaIndex (2,5,7),false,(2943/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[221, 9, 261, 267, 220, 13],⟨areaIndex (3,4,7),false,(453713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 251, 259, 261, 32, 258, 11],⟨areaIndex (3,4,8),true,(143961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 252, 260, 262, 40, 11],⟨areaIndex (3,5,8),true,(149813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 253, 261, 263, 40, 23],⟨areaIndex (5,8,9),true,(33513/250000)⟩⟩, .regular ⟨.polynomial 15,[12, 254],⟨areaIndex (2,3,5),true,(361391/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(361391/500000)⟩, ⟨areaIndex (5,8,9),true,(33513/250000)⟩, ⟨areaIndex (3,5,8),true,(149813/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(143961/1000000)⟩, ⟨areaIndex (3,4,7),false,(453713/1000000)⟩, ⟨areaIndex (2,5,7),false,(2943/5000)⟩,
   ⟨areaIndex (1,2,7),true,(129321/1000000)⟩, ⟨areaIndex (0,2,7),true,(124887/1000000)⟩, ⟨areaIndex (3,8,9),true,(6159/62500)⟩,
   ⟨areaIndex (0,5,8),true,(121449/1000000)⟩, ⟨areaIndex (0,7,8),true,(101141/1000000)⟩, ⟨areaIndex (7,8,9),true,(99023/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 16,[255, 11],⟨areaIndex (2,5,9),true,(698873/1000000)⟩⟩, .regular ⟨.polynomial 17,[291, 288, 4],⟨areaIndex (0,3,4),true,(329961/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[292, 11, 4],⟨areaIndex (0,3,5),true,(182131/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 13, 258],⟨areaIndex (0,5,7),true,(31559/100000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 27, 5],⟨areaIndex (0,5,9),true,(178351/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 282, 277],⟨areaIndex (1,2,3),true,(315321/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[278, 274, 21],⟨areaIndex (2,3,4),true,(347297/1000000)⟩⟩, .regular ⟨.polynomial 24,[279, 270, 20],⟨areaIndex (2,3,8),true,(77233/250000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 274, 27, 280, 234],⟨areaIndex (1,2,7),true,(5173/40000)⟩⟩, .regular ⟨.polynomial 3,[281, 8, 279, 275, 235],⟨areaIndex (2,7,9),true,(100267/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 268, 34, 270, 14],⟨areaIndex (0,3,9),true,(3733/40000)⟩⟩, .regular ⟨.polynomial 26,[11, 271, 281, 273, 236],⟨areaIndex (3,5,9),true,(4209/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(4209/40000)⟩, ⟨areaIndex (0,3,9),true,(3733/40000)⟩, ⟨areaIndex (2,7,9),true,(100267/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(5173/40000)⟩, ⟨areaIndex (2,3,8),true,(77233/250000)⟩, ⟨areaIndex (2,3,4),true,(347297/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(315321/1000000)⟩, ⟨areaIndex (0,5,9),true,(178351/500000)⟩, ⟨areaIndex (0,5,7),true,(31559/100000)⟩,
   ⟨areaIndex (0,3,5),true,(182131/500000)⟩, ⟨areaIndex (0,3,4),true,(329961/1000000)⟩, ⟨areaIndex (2,5,9),true,(698873/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[308, 12, 9, 31, 258],⟨areaIndex (0,2,5),true,(91947/500000)⟩⟩, .regular ⟨.polynomial 28,[32, 15, 291, 278, 239],⟨areaIndex (1,5,8),true,(57139/500000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 269, 279, 28, 19],⟨areaIndex (3,5,8),true,(74907/500000)⟩⟩, .regular ⟨.polynomial 8,[11, 285, 298, 15, 10, 287, 268],⟨areaIndex (5,7,9),true,(149563/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[274, 3, 299, 16, 5, 282, 256],⟨areaIndex (0,3,7),true,(15669/125000)⟩⟩, .regular ⟨.polynomial 9,[307, 26, 2],⟨areaIndex (0,3,5),true,(364263/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 295, 290],⟨areaIndex (1,2,3),true,(12613/40000)⟩⟩, .regular ⟨.polynomial 32,[5, 31, 274],⟨areaIndex (1,5,7),true,(82499/250000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(12613/40000)⟩⟩, .regular ⟨.polynomial 13,[21],⟨areaIndex (3,4,5),false,(138609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, false⟩,[274, 12, 305, 29, 319, 270, 266],⟨areaIndex (1,4,7),false,(363783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[275, 13, 306, 30, 21, 16, 283],⟨areaIndex (3,4,7),true,(5041/31250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5041/31250)⟩, ⟨areaIndex (1,4,7),false,(363783/500000)⟩, ⟨areaIndex (3,4,5),false,(138609/500000)⟩,
   ⟨areaIndex (1,2,5),true,(12613/40000)⟩, ⟨areaIndex (1,5,7),true,(82499/250000)⟩, ⟨areaIndex (1,2,3),true,(12613/40000)⟩,
   ⟨areaIndex (0,3,5),true,(364263/1000000)⟩, ⟨areaIndex (0,3,7),true,(15669/125000)⟩, ⟨areaIndex (5,7,9),true,(149563/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(74907/500000)⟩, ⟨areaIndex (1,5,8),true,(57139/500000)⟩, ⟨areaIndex (0,2,5),true,(91947/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[276, 14, 307, 31, 6, 24, 12],⟨areaIndex (3,5,7),true,(112703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[277, 15, 308, 32, 315, 17, 33],⟨areaIndex (3,7,8),true,(122933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[276, 11, 35, 316, 241, 303, 6],⟨areaIndex (1,7,8),true,(61361/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[277, 12, 36, 317, 310, 285, 11],⟨areaIndex (7,8,9),true,(6189/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 284, 1, 303, 324, 316, 24],⟨areaIndex (0,5,8),true,(30363/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[255, 4, 295, 301, 322, 16],⟨areaIndex (0,2,7),true,(124891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[256, 5, 296, 302, 11, 9],⟨areaIndex (1,2,7),true,(8083/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[257, 6, 297, 303, 257],⟨areaIndex (2,5,7),false,(294297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[258, 7, 298, 304, 257, 10],⟨areaIndex (3,4,7),false,(28357/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 288, 296, 298, 26, 295, 9],⟨areaIndex (3,4,8),true,(143973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 289, 297, 299, 34, 9],⟨areaIndex (3,5,8),true,(149817/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 290],⟨areaIndex (2,3,5),true,(722783/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(722783/1000000)⟩, ⟨areaIndex (3,5,8),true,(149817/1000000)⟩, ⟨areaIndex (3,4,8),true,(143973/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(28357/62500)⟩, ⟨areaIndex (2,5,7),false,(294297/500000)⟩, ⟨areaIndex (1,2,7),true,(8083/62500)⟩,
   ⟨areaIndex (0,2,7),true,(124891/1000000)⟩, ⟨areaIndex (0,5,8),true,(30363/250000)⟩, ⟨areaIndex (7,8,9),true,(6189/62500)⟩,
   ⟨areaIndex (1,7,8),true,(61361/500000)⟩, ⟨areaIndex (3,7,8),true,(122933/1000000)⟩, ⟨areaIndex (3,5,7),true,(112703/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 16,[291, 8],⟨areaIndex (2,5,9),true,(349437/500000)⟩⟩, .regular ⟨.polynomial 17,[327, 324, 3],⟨areaIndex (0,3,4),true,(329973/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[328, 9, 3],⟨areaIndex (0,3,5),true,(364269/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 316, 311],⟨areaIndex (1,2,3),true,(4927/15625)⟩⟩,
   .regular ⟨.polynomial 23,[312, 308, 16],⟨areaIndex (2,3,4),true,(21707/62500)⟩⟩, .regular ⟨.polynomial 25,[1, 307, 20, 313, 267],⟨areaIndex (1,2,7),true,(129329/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 300, 25, 302, 9],⟨areaIndex (0,3,9),true,(9333/100000)⟩⟩, .regular ⟨.polynomial 27,[339, 7, 4, 22, 289],⟨areaIndex (0,2,5),true,(183903/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 9, 322, 309, 270],⟨areaIndex (1,5,8),true,(57141/500000)⟩⟩, .regular ⟨.polynomial 35,[310, 29, 8, 300, 13],⟨areaIndex (5,8,9),true,(16757/125000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 17, 10, 256, 25, 336, 292],⟨areaIndex (0,2,8),true,(28509/200000)⟩⟩, .regular ⟨.polynomial 31,[337, 10, 55, 3, 4, 312, 273],⟨areaIndex (0,8,9),true,(10121/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(10121/100000)⟩, ⟨areaIndex (0,2,8),true,(28509/200000)⟩, ⟨areaIndex (5,8,9),true,(16757/125000)⟩,
   ⟨areaIndex (1,5,8),true,(57141/500000)⟩, ⟨areaIndex (0,2,5),true,(183903/1000000)⟩, ⟨areaIndex (0,3,9),true,(9333/100000)⟩,
   ⟨areaIndex (1,2,7),true,(129329/1000000)⟩, ⟨areaIndex (2,3,4),true,(21707/62500)⟩, ⟨areaIndex (1,2,3),true,(4927/15625)⟩,
   ⟨areaIndex (0,3,5),true,(364269/1000000)⟩, ⟨areaIndex (0,3,4),true,(329973/1000000)⟩, ⟨areaIndex (2,5,9),true,(349437/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[19, 0, 2],⟨areaIndex (0,5,9),true,(178359/500000)⟩⟩, .regular ⟨.polynomial 30,[7, 326, 321],⟨areaIndex (1,2,3),true,(315329/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 23, 305],⟨areaIndex (1,5,7),true,(82501/250000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(315329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[304, 42, 335, 22, 14, 11, 312],⟨areaIndex (3,4,7),true,(40329/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[305, 43, 336, 23, 14, 17, 41],⟨areaIndex (3,5,7),true,(225407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[304, 19, 25, 344, 269, 331, 3],⟨areaIndex (1,7,8),true,(122723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[304, 327, 332, 13, 265, 8, 345],⟨areaIndex (0,7,8),true,(12643/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[282, 2, 322, 328, 349, 12],⟨areaIndex (0,2,7),true,(31223/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[283, 3, 323, 329, 7, 5],⟨areaIndex (1,2,7),true,(12933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[284, 4, 324, 330, 284],⟨areaIndex (2,5,7),false,(588593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 314, 322, 324, 18, 321, 6],⟨areaIndex (3,4,8),true,(17997/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(17997/125000)⟩, ⟨areaIndex (2,5,7),false,(588593/1000000)⟩, ⟨areaIndex (1,2,7),true,(12933/100000)⟩,
   ⟨areaIndex (0,2,7),true,(31223/250000)⟩, ⟨areaIndex (0,7,8),true,(12643/125000)⟩, ⟨areaIndex (1,7,8),true,(122723/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(225407/1000000)⟩, ⟨areaIndex (3,4,7),true,(40329/250000)⟩, ⟨areaIndex (1,2,5),true,(315329/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(82501/250000)⟩, ⟨areaIndex (1,2,3),true,(315329/1000000)⟩, ⟨areaIndex (0,5,9),true,(178359/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 17,[350, 347, 0],⟨areaIndex (0,3,4),true,(41247/125000)⟩⟩, .regular ⟨.polynomial 19,[32, 5, 316],⟨areaIndex (0,5,7),true,(78899/250000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 339, 334],⟨areaIndex (1,2,3),true,(31533/100000)⟩⟩, .regular ⟨.polynomial 22,[338, 8, 319],⟨areaIndex (1,4,7),true,(308723/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[336, 332, 11],⟨areaIndex (2,3,4),true,(86829/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[317, 55, 348, 8, 4, 0, 325],⟨areaIndex (3,4,7),true,(161317/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[338, 334, 0],⟨areaIndex (2,3,4),true,(347317/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(347317/1000000)⟩, ⟨areaIndex (3,4,7),true,(161317/1000000)⟩, ⟨areaIndex (2,3,4),true,(86829/250000)⟩,
   ⟨areaIndex (1,4,7),true,(308723/1000000)⟩, ⟨areaIndex (1,2,3),true,(31533/100000)⟩, ⟨areaIndex (0,5,7),true,(78899/250000)⟩,
   ⟨areaIndex (0,3,4),true,(41247/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(364269/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(873189/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(78899/250000)⟩, ⟨areaIndex (0,5,8),true,(30363/250000)⟩, ⟨areaIndex (0,5,9),true,(178359/500000)⟩,
   ⟨areaIndex (0,7,8),true,(12643/125000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(31533/100000)⟩,
   ⟨areaIndex (1,2,7),true,(12933/100000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(308723/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347317/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(349437/500000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmStage0
