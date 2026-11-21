module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(545183/1000000)), ((21139/200000),(589857/1000000)), ((180817/250000),(881577/1000000)), ((592651/1000000),(907/1000)), ((180817/250000),(881577/1000000)), ((592651/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((37399/100000),(87891/125000)), ((220933/500000),(141417/200000)), ((141813/1000000),(240341/500000)), ((366937/1000000),(809981/1000000)), ((6899/8000),(1)), ((119863/1000000),(260657/500000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(81722716769/125000000000)⟩, ⟨areaIndex (2,5,7),false,(258795947373/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(233184019/250000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,7),false,(54861452397/100000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(131979829027/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(864152545409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(18722444619/25000000000)⟩, ⟨areaIndex (0,1,3),false,(758603290169/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(180817/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(133411/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(135847454591/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(112811099261/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(180817/250000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (81722716769/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (258795947373/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (233184019/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (54861452397/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (131979829027/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (864152545409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (18722444619/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (758603290169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (180817/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (133411/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (135847454591/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (112811099261/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (180817/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 1 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 7 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 0 3 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 2 3 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 5 0 1 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 3 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 2 3 4 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,5,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,5,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,8,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,5,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 5 0 1 3 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 0 3 4 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 0 4 7 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,4,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,5,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (0,1,4) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 4 1 5 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 4 7 2 3 8 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,5,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,4,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (1,5,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,3,5) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,5,9) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,0,5,7,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (1,2,4,7)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,2,5,7)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,3,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (0,2,3) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 7 9 0 2 3 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,3,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[56, 48, 54, 53, 15],⟨areaIndex (0,2,5),true,(7779/62500)⟩⟩, .regular ⟨.polynomial 1,[54, 50, 53, 52, 15],⟨areaIndex (0,4,7),true,(23893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 41, 56, 45, 17],⟨areaIndex (1,2,5),true,(102749/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 40, 43, 41, 7],⟨areaIndex (1,3,7),true,(29819/250000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 33, 57, 46, 12],⟨areaIndex (0,2,9),true,(1223/12500)⟩⟩, .regular ⟨.polynomial 4,[61, 34, 58, 47, 17],⟨areaIndex (1,2,4),true,(35949/250000)⟩⟩,
   .regular ⟨.polynomial 5,[59, 34, 5, 36, 8],⟨areaIndex (0,2,7),true,(60507/250000)⟩⟩, .regular ⟨.polynomial 6,[4, 39, 49, 40, 7],⟨areaIndex (1,2,3),true,(14167/125000)⟩⟩,
   .regular ⟨.polynomial 7,[58, 4, 57, 48, 24],⟨areaIndex (3,5,7),true,(128947/1000000)⟩⟩, .regular ⟨.polynomial 8,[62, 47, 7, 3, 24],⟨areaIndex (2,4,7),true,(13521/125000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 1, 38, 36, 13],⟨areaIndex (4,5,7),true,(127807/1000000)⟩⟩, .regular ⟨.polynomial 10,[42, 30, 38, 0, 12],⟨areaIndex (4,5,8),true,(152919/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(152919/1000000)⟩, ⟨areaIndex (4,5,7),true,(127807/1000000)⟩, ⟨areaIndex (2,4,7),true,(13521/125000)⟩,
   ⟨areaIndex (3,5,7),true,(128947/1000000)⟩, ⟨areaIndex (1,2,3),true,(14167/125000)⟩, ⟨areaIndex (0,2,7),true,(60507/250000)⟩,
   ⟨areaIndex (1,2,4),true,(35949/250000)⟩, ⟨areaIndex (0,2,9),true,(1223/12500)⟩, ⟨areaIndex (1,3,7),true,(29819/250000)⟩,
   ⟨areaIndex (1,2,5),true,(102749/1000000)⟩, ⟨areaIndex (0,4,7),true,(23893/250000)⟩, ⟨areaIndex (0,2,5),true,(7779/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[51, 61, 49, 63, 50, 62, 28],⟨areaIndex (4,5,7),true,(33849/200000)⟩⟩, .regular ⟨.polynomial 12,[41, 60, 32, 66, 40, 11, 23],⟨areaIndex (2,7,8),true,(65793/500000)⟩⟩,
   .regular ⟨.polynomial 13,[48, 60, 40, 7, 45, 63, 17],⟨areaIndex (0,4,7),true,(131669/1000000)⟩⟩, .regular ⟨.polynomial 14,[65, 53, 61, 56, 64, 54, 30],⟨areaIndex (3,5,7),true,(87527/500000)⟩⟩,
   .regular ⟨.polynomial 15,[49, 54, 0, 10, 44, 57, 20],⟨areaIndex (2,3,7),true,(147829/1000000)⟩⟩, .regular ⟨.polynomial 16,[72, 45, 55, 16, 2, 14, 19],⟨areaIndex (0,1,7),true,(116773/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[69, 45, 42, 17, 65, 51, 20],⟨areaIndex (0,3,8),true,(1573/15625)⟩⟩, .regular ⟨.polynomial 18,[60, 47, 44, 16, 57, 52, 21],⟨areaIndex (1,3,7),true,(26023/200000)⟩⟩,
   .regular ⟨.polynomial 19,[54, 39, 46, 6, 51, 42, 23],⟨areaIndex (4,7,8),true,(48521/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 6, 59],⟨areaIndex (0,1,4),true,(170721/500000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 71, 5],⟨areaIndex (0,2,3),true,(482857/1000000)⟩⟩, .regular ⟨.polynomial 22,[70, 68, 11],⟨areaIndex (0,4,5),true,(338919/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(338919/1000000)⟩, ⟨areaIndex (0,2,3),true,(482857/1000000)⟩, ⟨areaIndex (0,1,4),true,(170721/500000)⟩,
   ⟨areaIndex (4,7,8),true,(48521/500000)⟩, ⟨areaIndex (1,3,7),true,(26023/200000)⟩, ⟨areaIndex (0,3,8),true,(1573/15625)⟩,
   ⟨areaIndex (0,1,7),true,(116773/1000000)⟩, ⟨areaIndex (2,3,7),true,(147829/1000000)⟩, ⟨areaIndex (3,5,7),true,(87527/500000)⟩,
   ⟨areaIndex (0,4,7),true,(131669/1000000)⟩, ⟨areaIndex (2,7,8),true,(65793/500000)⟩, ⟨areaIndex (4,5,7),true,(33849/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[14, 10, 3],⟨areaIndex (2,4,8),true,(84199/250000)⟩⟩, .regular ⟨.polynomial 24,[52, 11, 44],⟨areaIndex (2,5,7),true,(158793/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 47, 44],⟨areaIndex (3,5,9),true,(180527/500000)⟩⟩, .regular ⟨.polynomial 26,[14, 47, 45],⟨areaIndex (4,5,9),true,(71049/200000)⟩⟩,
   .regular ⟨.polynomial 27,[0],⟨areaIndex (2,5,9),false,(128951/200000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (0,2,5),true,(338919/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[47, 11, 80, 13, 7, 70, 57],⟨areaIndex (4,5,7),true,(104429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[47, 70, 17, 14, 9, 24, 66],⟨areaIndex (2,3,7),true,(160017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[48, 71, 18, 15, 86, 27],⟨areaIndex (2,4,7),true,(115099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[48, 1, 83, 27, 81, 9, 58],⟨areaIndex (4,7,8),true,(119237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[45, 23, 80, 82, 84, 60, 19],⟨areaIndex (3,7,8),true,(51417/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(51417/500000)⟩, ⟨areaIndex (4,7,8),true,(119237/1000000)⟩, ⟨areaIndex (2,4,7),true,(115099/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(160017/1000000)⟩, ⟨areaIndex (4,5,7),true,(104429/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(338919/1000000)⟩, ⟨areaIndex (2,5,9),false,(128951/200000)⟩, ⟨areaIndex (4,5,9),true,(71049/200000)⟩,
   ⟨areaIndex (3,5,9),true,(180527/500000)⟩, ⟨areaIndex (2,5,7),true,(158793/500000)⟩, ⟨areaIndex (2,4,8),true,(84199/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[40, 4, 73, 74, 40],⟨areaIndex (1,5,7),false,(579719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[41, 5, 74, 75, 29, 71, 70],⟨areaIndex (2,3,7),true,(176201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[1, 57, 73, 74, 79, 64, 63],⟨areaIndex (3,4,8),true,(10143/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[8, 23, 13, 1, 8],⟨areaIndex (3,5,7),false,(413213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[42, 8, 14, 6, 96, 18, 94],⟨areaIndex (0,1,7),true,(73/400)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[43, 9, 15, 7, 94, 11],⟨areaIndex (0,2,7),true,(76201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[44, 10, 16, 8, 74, 65, 15],⟨areaIndex (3,7,9),true,(127997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[44, 62, 29, 70, 13, 89],⟨areaIndex (0,5,8),true,(55513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[45, 63, 30, 71, 77, 28],⟨areaIndex (3,5,8),true,(3123/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[46, 64, 31, 72, 76, 13],⟨areaIndex (4,5,8),true,(83741/500000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 65],⟨areaIndex (1,4,5),true,(719087/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 66],⟨areaIndex (2,3,5),true,(175671/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(175671/250000)⟩, ⟨areaIndex (1,4,5),true,(719087/1000000)⟩, ⟨areaIndex (4,5,8),true,(83741/500000)⟩,
   ⟨areaIndex (3,5,8),true,(3123/20000)⟩, ⟨areaIndex (0,5,8),true,(55513/500000)⟩, ⟨areaIndex (3,7,9),true,(127997/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(76201/250000)⟩, ⟨areaIndex (0,1,7),true,(73/400)⟩, ⟨areaIndex (3,5,7),false,(413213/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(10143/100000)⟩, ⟨areaIndex (2,3,7),true,(176201/1000000)⟩, ⟨areaIndex (1,5,7),false,(579719/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[7, 97, 28],⟨areaIndex (0,1,3),true,(81123/200000)⟩⟩, .regular ⟨.polynomial 33,[30, 5, 4],⟨areaIndex (0,3,5),true,(45981/125000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 94, 69],⟨areaIndex (0,5,7),true,(148513/500000)⟩⟩, .regular ⟨.polynomial 35,[53, 78, 5],⟨areaIndex (2,4,8),false,(124219/200000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 9, 69],⟨areaIndex (3,8,9),true,(323831/1000000)⟩⟩, .regular ⟨.polynomial 37,[21, 73, 71],⟨areaIndex (4,5,9),true,(197429/500000)⟩⟩,
   .regular ⟨.polynomial 38,[110, 85, 24, 48, 67],⟨areaIndex (1,2,5),true,(131581/1000000)⟩⟩, .regular ⟨.polynomial 39,[25, 87, 50, 7, 69],⟨areaIndex (2,5,9),true,(1813/15625)⟩⟩,
   .regular ⟨.polynomial 6,[1, 88, 98, 8, 27],⟨areaIndex (1,2,3),true,(24067/200000)⟩⟩, .regular ⟨.polynomial 40,[27, 76, 6, 84, 58],⟨areaIndex (0,5,8),true,(22853/200000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 26, 11, 32, 60],⟨areaIndex (1,5,7),true,(145111/500000)⟩⟩, .regular ⟨.polynomial 42,[4, 13, 12, 86, 61],⟨areaIndex (1,5,8),true,(12607/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(12607/125000)⟩, ⟨areaIndex (1,5,7),true,(145111/500000)⟩, ⟨areaIndex (0,5,8),true,(22853/200000)⟩,
   ⟨areaIndex (1,2,3),true,(24067/200000)⟩, ⟨areaIndex (2,5,9),true,(1813/15625)⟩, ⟨areaIndex (1,2,5),true,(131581/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(197429/500000)⟩, ⟨areaIndex (3,8,9),true,(323831/1000000)⟩, ⟨areaIndex (2,4,8),false,(124219/200000)⟩,
   ⟨areaIndex (0,5,7),true,(148513/500000)⟩, ⟨areaIndex (0,3,5),true,(45981/125000)⟩, ⟨areaIndex (0,1,3),true,(81123/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[40, 79, 1, 24, 20],⟨areaIndex (1,7,8),true,(10151/100000)⟩⟩, .regular ⟨.polynomial 12,[35, 108, 80, 114, 88, 46, 71],⟨areaIndex (2,7,8),true,(70269/500000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 100, 11, 103, 111, 15, 77],⟨areaIndex (3,5,7),true,(192707/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 37, 43, 33, 112, 8, 32],⟨areaIndex (0,1,7),true,(204137/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[115, 38, 89, 34, 113, 95, 33],⟨areaIndex (0,4,7),true,(156479/1000000)⟩⟩, .regular ⟨.polynomial 17,[116, 92, 26, 35, 112, 17, 67],⟨areaIndex (0,3,8),true,(127453/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 93, 31, 36, 113, 40, 68],⟨areaIndex (0,7,8),true,(1917/20000)⟩⟩, .regular ⟨.polynomial 18,[108, 41, 92, 12, 105, 19, 69],⟨areaIndex (1,3,7),true,(35111/250000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 3, 106],⟨areaIndex (0,1,4),true,(28351/62500)⟩⟩, .regular ⟨.polynomial 22,[116, 11, 23],⟨areaIndex (0,4,5),true,(374747/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 3, 89],⟨areaIndex (0,5,7),true,(60623/200000)⟩⟩, .regular ⟨.polynomial 48,[109, 10, 36],⟨areaIndex (1,4,8),true,(313747/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(313747/1000000)⟩, ⟨areaIndex (0,5,7),true,(60623/200000)⟩, ⟨areaIndex (0,4,5),true,(374747/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(28351/62500)⟩, ⟨areaIndex (1,3,7),true,(35111/250000)⟩, ⟨areaIndex (0,7,8),true,(1917/20000)⟩,
   ⟨areaIndex (0,3,8),true,(127453/1000000)⟩, ⟨areaIndex (0,4,7),true,(156479/1000000)⟩, ⟨areaIndex (0,1,7),true,(204137/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(192707/1000000)⟩, ⟨areaIndex (2,7,8),true,(70269/500000)⟩, ⟨areaIndex (1,7,8),true,(10151/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[12, 11, 91],⟨areaIndex (1,5,7),true,(147683/500000)⟩⟩, .regular ⟨.polynomial 23,[39, 11, 38],⟨areaIndex (2,4,8),true,(187437/500000)⟩⟩,
   .regular ⟨.polynomial 24,[101, 12, 93],⟨areaIndex (2,5,7),true,(163269/500000)⟩⟩, .regular ⟨.polynomial 27,[21],⟨areaIndex (2,5,9),false,(302571/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(374747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[93, 9, 126, 13, 7, 30, 103],⟨areaIndex (4,5,7),true,(44383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[93, 116, 13, 14, 131, 72],⟨areaIndex (2,4,7),true,(59931/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[94, 117, 14, 15, 2, 24, 81],⟨areaIndex (2,5,7),false,(513869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[94, 42, 129, 38, 127, 6, 41],⟨areaIndex (4,7,8),true,(31577/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[91, 35, 23, 128, 130, 106, 18],⟨areaIndex (3,7,8),true,(2099/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[86, 4, 9, 120, 86],⟨areaIndex (1,5,7),false,(283331/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[87, 5, 10, 121, 26, 117, 35],⟨areaIndex (2,3,7),true,(180539/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(180539/1000000)⟩, ⟨areaIndex (1,5,7),false,(283331/500000)⟩, ⟨areaIndex (3,7,8),true,(2099/20000)⟩,
   ⟨areaIndex (4,7,8),true,(31577/250000)⟩, ⟨areaIndex (2,5,7),false,(513869/1000000)⟩, ⟨areaIndex (2,4,7),true,(59931/500000)⟩,
   ⟨areaIndex (4,5,7),true,(44383/200000)⟩, ⟨areaIndex (0,2,5),true,(374747/1000000)⟩, ⟨areaIndex (2,5,9),false,(302571/500000)⟩,
   ⟨areaIndex (2,5,7),true,(163269/500000)⟩, ⟨areaIndex (2,4,8),true,(187437/500000)⟩, ⟨areaIndex (1,5,7),true,(147683/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[88, 38, 24, 12, 126, 113, 28],⟨areaIndex (2,8,9),true,(25299/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 104, 24, 25, 126, 111, 110],⟨areaIndex (3,4,8),true,(12703/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[55, 23, 11, 2, 55],⟨areaIndex (2,3,7),false,(77551/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[89, 9, 12, 8, 143, 18, 141],⟨areaIndex (0,1,7),true,(56643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[90, 10, 13, 9, 141, 11],⟨areaIndex (0,2,7),true,(318851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[37, 8, 27, 10, 121, 112, 36],⟨areaIndex (3,7,9),true,(68773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[10, 109, 28, 117, 13, 19],⟨areaIndex (0,5,8),true,(122679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[11, 110, 29, 118, 60, 4],⟨areaIndex (2,3,8),false,(648879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 111, 30, 119, 44, 29],⟨areaIndex (3,5,8),true,(162047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[13, 112, 31, 120, 124, 15],⟨areaIndex (4,5,8),true,(171059/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 113],⟨areaIndex (1,4,5),true,(363079/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 114],⟨areaIndex (2,3,5),true,(881/1250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(881/1250)⟩, ⟨areaIndex (1,4,5),true,(363079/500000)⟩, ⟨areaIndex (4,5,8),true,(171059/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(162047/1000000)⟩, ⟨areaIndex (2,3,8),false,(648879/1000000)⟩, ⟨areaIndex (0,5,8),true,(122679/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(68773/500000)⟩, ⟨areaIndex (0,2,7),true,(318851/1000000)⟩, ⟨areaIndex (0,1,7),true,(56643/250000)⟩,
   ⟨areaIndex (2,3,7),false,(77551/200000)⟩, ⟨areaIndex (3,4,8),true,(12703/125000)⟩, ⟨areaIndex (2,8,9),true,(25299/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 50,[15, 115],⟨areaIndex (2,4,5),true,(363079/500000)⟩⟩, .regular ⟨.polynomial 51,[9, 32, 135],⟨areaIndex (0,1,4),true,(476051/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[32, 7, 5],⟨areaIndex (0,3,5),true,(412179/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 32, 118],⟨areaIndex (0,5,7),true,(311529/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[102, 127, 6],⟨areaIndex (2,4,8),false,(308759/500000)⟩⟩, .regular ⟨.polynomial 36,[19, 11, 118],⟨areaIndex (3,8,9),true,(41937/125000)⟩⟩,
   .regular ⟨.polynomial 38,[158, 5, 25, 96, 115],⟨areaIndex (1,2,5),true,(13773/100000)⟩⟩, .regular ⟨.polynomial 39,[26, 135, 98, 7, 117],⟨areaIndex (2,5,9),true,(1877/15625)⟩⟩,
   .regular ⟨.polynomial 6,[1, 136, 146, 8, 28],⟨areaIndex (1,2,3),true,(64741/500000)⟩⟩, .regular ⟨.polynomial 52,[158, 19, 152, 139, 4],⟨areaIndex (0,3,4),true,(136861/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 125, 6, 133, 26],⟨areaIndex (0,5,8),true,(62101/500000)⟩⟩, .regular ⟨.polynomial 41,[4, 29, 12, 32, 109],⟨areaIndex (1,5,7),true,(7591/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(7591/25000)⟩, ⟨areaIndex (0,5,8),true,(62101/500000)⟩, ⟨areaIndex (0,3,4),true,(136861/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(64741/500000)⟩, ⟨areaIndex (2,5,9),true,(1877/15625)⟩, ⟨areaIndex (1,2,5),true,(13773/100000)⟩,
   ⟨areaIndex (3,8,9),true,(41937/125000)⟩, ⟨areaIndex (2,4,8),false,(308759/500000)⟩, ⟨areaIndex (0,5,7),true,(311529/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(412179/1000000)⟩, ⟨areaIndex (0,1,4),true,(476051/1000000)⟩, ⟨areaIndex (2,4,5),true,(363079/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[5, 14, 13, 135, 110],⟨areaIndex (1,5,8),true,(103329/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 128, 136, 31, 29],⟨areaIndex (4,5,8),true,(85791/500000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 157, 129, 12, 1, 45, 120],⟨areaIndex (1,7,8),true,(114291/1000000)⟩⟩, .regular ⟨.polynomial 12,[36, 158, 130, 164, 138, 46, 121],⟨areaIndex (2,7,8),true,(18073/125000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 150, 12, 153, 161, 17, 127],⟨areaIndex (3,5,7),true,(201909/1000000)⟩⟩, .regular ⟨.polynomial 16,[15, 38, 151, 36, 48, 10, 115],⟨areaIndex (0,1,7),true,(24031/100000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 39, 139, 37, 163, 17, 83],⟨areaIndex (0,4,7),true,(81077/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 142, 29, 38, 162, 19, 117],⟨areaIndex (0,3,8),true,(32997/250000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 143, 35, 39, 163, 41, 118],⟨areaIndex (0,7,8),true,(21049/200000)⟩⟩, .regular ⟨.polynomial 18,[158, 42, 142, 14, 155, 21, 119],⟨areaIndex (1,3,7),true,(142793/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 39, 33, 143, 150, 37, 26],⟨areaIndex (4,7,9),true,(4729/50000)⟩⟩, .regular ⟨.polynomial 20,[5, 4, 157],⟨areaIndex (0,1,4),true,(61933/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(61933/125000)⟩, ⟨areaIndex (4,7,9),true,(4729/50000)⟩, ⟨areaIndex (1,3,7),true,(142793/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(21049/200000)⟩, ⟨areaIndex (0,3,8),true,(32997/250000)⟩, ⟨areaIndex (0,4,7),true,(81077/500000)⟩,
   ⟨areaIndex (0,1,7),true,(24031/100000)⟩, ⟨areaIndex (3,5,7),true,(201909/1000000)⟩, ⟨areaIndex (2,7,8),true,(18073/125000)⟩,
   ⟨areaIndex (1,7,8),true,(114291/1000000)⟩, ⟨areaIndex (4,5,8),true,(85791/500000)⟩, ⟨areaIndex (1,5,8),true,(103329/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[167, 13, 10],⟨areaIndex (0,4,5),true,(24299/62500)⟩⟩, .regular ⟨.polynomial 47,[14, 4, 140],⟨areaIndex (0,5,7),true,(322447/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[160, 11, 41],⟨areaIndex (1,4,8),true,(333599/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 12, 142],⟨areaIndex (1,5,7),true,(15531/50000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 49, 11],⟨areaIndex (2,3,5),true,(354493/500000)⟩⟩, .regular ⟨.polynomial 56,[127, 152, 15],⟨areaIndex (2,4,8),false,(123399/200000)⟩⟩,
   .regular ⟨.polynomial 23,[47, 14, 45],⟨areaIndex (2,4,8),true,(195377/500000)⟩⟩, .regular ⟨.polynomial 24,[154, 15, 146],⟨areaIndex (2,5,7),true,(41323/125000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 9, 146],⟨areaIndex (4,5,9),true,(81899/200000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (2,5,9),false,(118101/200000)⟩⟩,
   .regular ⟨.polynomial 28,[9],⟨areaIndex (0,2,5),true,(24299/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[147, 13, 180, 17, 10, 36, 157],⟨areaIndex (4,5,7),true,(226297/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(226297/1000000)⟩, ⟨areaIndex (0,2,5),true,(24299/62500)⟩, ⟨areaIndex (2,5,9),false,(118101/200000)⟩,
   ⟨areaIndex (4,5,9),true,(81899/200000)⟩, ⟨areaIndex (2,5,7),true,(41323/125000)⟩, ⟨areaIndex (2,4,8),true,(195377/500000)⟩,
   ⟨areaIndex (2,4,8),false,(123399/200000)⟩, ⟨areaIndex (2,3,5),true,(354493/500000)⟩, ⟨areaIndex (1,5,7),true,(15531/50000)⟩,
   ⟨areaIndex (1,4,8),true,(333599/1000000)⟩, ⟨areaIndex (0,5,7),true,(322447/1000000)⟩, ⟨areaIndex (0,4,5),true,(24299/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[147, 170, 17, 18, 188, 145],⟨areaIndex (0,2,7),false,(280541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[148, 171, 18, 19, 186, 127],⟨areaIndex (2,4,7),true,(15119/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[149, 172, 19, 20, 3, 31, 136],⟨areaIndex (2,5,7),false,(503117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[149, 51, 184, 46, 182, 8, 49],⟨areaIndex (4,7,8),true,(64113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[146, 26, 29, 183, 185, 161, 23],⟨areaIndex (3,7,8),true,(106053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[142, 24, 13, 19, 179, 169, 33],⟨areaIndex (2,7,9),true,(6057/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[142, 6, 14, 176, 142],⟨areaIndex (1,5,7),false,(14057/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[143, 7, 15, 177, 34, 173, 14],⟨areaIndex (2,3,7),true,(183561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[144, 30, 31, 17, 182, 169, 36],⟨areaIndex (2,8,9),true,(20653/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 160, 30, 32, 182, 167, 166],⟨areaIndex (3,4,8),true,(25423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, true⟩,[111, 29, 14, 2, 136, 183, 146],⟨areaIndex (1,4,7),false,(69737/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[112, 30, 15, 3, 112],⟨areaIndex (2,3,7),false,(374507/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(374507/1000000)⟩, ⟨areaIndex (1,4,7),false,(69737/250000)⟩, ⟨areaIndex (3,4,8),true,(25423/250000)⟩,
   ⟨areaIndex (2,8,9),true,(20653/200000)⟩, ⟨areaIndex (2,3,7),true,(183561/1000000)⟩, ⟨areaIndex (1,5,7),false,(14057/25000)⟩,
   ⟨areaIndex (2,7,9),true,(6057/62500)⟩, ⟨areaIndex (3,7,8),true,(106053/1000000)⟩, ⟨areaIndex (4,7,8),true,(64113/500000)⟩,
   ⟨areaIndex (2,5,7),false,(503117/1000000)⟩, ⟨areaIndex (2,4,7),true,(15119/125000)⟩, ⟨areaIndex (0,2,7),false,(280541/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[146, 12, 16, 10, 200, 24, 198],⟨areaIndex (0,1,7),true,(3049/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[147, 13, 17, 11, 198, 14],⟨areaIndex (0,2,7),true,(4057/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[148, 36, 173, 19, 43, 51],⟨areaIndex (1,5,8),true,(10341/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[21, 11, 35, 13, 179, 170, 45],⟨areaIndex (3,7,9),true,(140537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[13, 167, 36, 175, 17, 26],⟨areaIndex (0,5,8),true,(131469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[14, 168, 37, 176, 156, 155],⟨areaIndex (1,2,8),false,(590453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[15, 169, 38, 177, 144, 154, 7],⟨areaIndex (1,4,8),false,(116129/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[16, 170, 39, 178, 120, 7],⟨areaIndex (2,3,8),false,(320457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[17, 171, 40, 179, 27, 39],⟨areaIndex (3,5,8),true,(21047/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[18, 172, 41, 180, 56, 21],⟨areaIndex (4,5,8),true,(176059/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 173],⟨areaIndex (1,3,5),true,(705903/1000000)⟩⟩, .regular ⟨.polynomial 30,[19, 174],⟨areaIndex (1,4,5),true,(182019/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(182019/250000)⟩, ⟨areaIndex (1,3,5),true,(705903/1000000)⟩, ⟨areaIndex (4,5,8),true,(176059/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(21047/125000)⟩, ⟨areaIndex (2,3,8),false,(320457/500000)⟩, ⟨areaIndex (1,4,8),false,(116129/200000)⟩,
   ⟨areaIndex (1,2,8),false,(590453/1000000)⟩, ⟨areaIndex (0,5,8),true,(131469/1000000)⟩, ⟨areaIndex (3,7,9),true,(140537/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(10341/100000)⟩, ⟨areaIndex (0,2,7),true,(4057/12500)⟩, ⟨areaIndex (0,1,7),true,(3049/12500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[20, 175],⟨areaIndex (2,4,5),true,(182019/250000)⟩⟩, .regular ⟨.polynomial 51,[12, 42, 195],⟨areaIndex (0,1,4),true,(249537/500000)⟩⟩,
   .regular ⟨.polynomial 33,[42, 9, 5],⟨areaIndex (0,3,5),true,(431833/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 42, 178],⟨areaIndex (0,5,7),true,(164857/500000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 49, 179],⟨areaIndex (1,5,7),true,(310701/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 33, 48],⟨areaIndex (2,3,5),true,(358027/500000)⟩⟩,
   .regular ⟨.polynomial 35,[164, 189, 8],⟨areaIndex (2,4,8),false,(306259/500000)⟩⟩, .regular ⟨.polynomial 60,[50, 15, 181],⟨areaIndex (3,5,9),true,(217723/500000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 16, 181],⟨areaIndex (3,8,9),true,(33959/100000)⟩⟩, .regular ⟨.polynomial 38,[221, 8, 34, 159, 178],⟨areaIndex (1,2,5),true,(70111/500000)⟩⟩,
   .regular ⟨.polynomial 61,[35, 28, 161, 38, 33],⟨areaIndex (2,5,9),true,(62399/500000)⟩⟩, .regular ⟨.polynomial 6,[1, 199, 209, 5, 37],⟨areaIndex (1,2,3),true,(16857/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(16857/125000)⟩, ⟨areaIndex (2,5,9),true,(62399/500000)⟩, ⟨areaIndex (1,2,5),true,(70111/500000)⟩,
   ⟨areaIndex (3,8,9),true,(33959/100000)⟩, ⟨areaIndex (3,5,9),true,(217723/500000)⟩, ⟨areaIndex (2,4,8),false,(306259/500000)⟩,
   ⟨areaIndex (2,3,5),true,(358027/500000)⟩, ⟨areaIndex (1,5,7),true,(310701/1000000)⟩, ⟨areaIndex (0,5,7),true,(164857/500000)⟩,
   ⟨areaIndex (0,3,5),true,(431833/1000000)⟩, ⟨areaIndex (0,1,4),true,(249537/500000)⟩, ⟨areaIndex (2,4,5),true,(182019/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 62,[0, 4, 13, 200, 137],⟨areaIndex (1,3,9),true,(34281/250000)⟩⟩, .regular ⟨.polynomial 52,[222, 27, 216, 203, 6],⟨areaIndex (0,3,4),true,(138059/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[39, 189, 10, 197, 35],⟨areaIndex (0,5,8),true,(33203/250000)⟩⟩, .regular ⟨.polynomial 42,[5, 17, 15, 198, 173],⟨areaIndex (1,5,8),true,(10481/100000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 191, 199, 40, 37],⟨areaIndex (4,5,8),true,(176413/1000000)⟩⟩, .regular ⟨.polynomial 53,[12, 220, 192, 15, 1, 58, 183],⟨areaIndex (1,7,8),true,(118963/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[46, 221, 193, 227, 201, 59, 184],⟨areaIndex (2,7,8),true,(145749/1000000)⟩⟩, .regular ⟨.polynomial 14,[16, 213, 15, 216, 224, 19, 190],⟨areaIndex (3,5,7),true,(104061/500000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 48, 214, 45, 61, 10, 178],⟨areaIndex (0,1,7),true,(126977/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 49, 202, 46, 226, 20, 146],⟨areaIndex (0,4,7),true,(82419/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 205, 36, 47, 225, 16, 180],⟨areaIndex (0,3,8),true,(134949/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 206, 43, 48, 226, 51, 181],⟨areaIndex (0,7,8),true,(27203/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(27203/250000)⟩, ⟨areaIndex (0,3,8),true,(134949/1000000)⟩, ⟨areaIndex (0,4,7),true,(82419/500000)⟩,
   ⟨areaIndex (0,1,7),true,(126977/500000)⟩, ⟨areaIndex (3,5,7),true,(104061/500000)⟩, ⟨areaIndex (2,7,8),true,(145749/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(118963/1000000)⟩, ⟨areaIndex (4,5,8),true,(176413/1000000)⟩, ⟨areaIndex (1,5,8),true,(10481/100000)⟩,
   ⟨areaIndex (0,5,8),true,(33203/250000)⟩, ⟨areaIndex (0,3,4),true,(138059/1000000)⟩, ⟨areaIndex (1,3,9),true,(34281/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[221, 52, 205, 14, 218, 18, 182],⟨areaIndex (1,3,7),true,(9057/62500)⟩⟩, .regular ⟨.polynomial 54,[16, 47, 40, 206, 213, 45, 29],⟨areaIndex (4,7,9),true,(97677/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 4, 220],⟨areaIndex (0,1,4),true,(31987/62500)⟩⟩, .regular ⟨.polynomial 22,[230, 12, 10],⟨areaIndex (0,4,5),true,(16089/40000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 4, 203],⟨areaIndex (0,5,7),true,(10457/31250)⟩⟩, .regular ⟨.polynomial 48,[223, 11, 49],⟨areaIndex (1,4,8),true,(340189/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 12, 205],⟨areaIndex (1,5,7),true,(316773/1000000)⟩⟩, .regular ⟨.polynomial 55,[47, 59, 11],⟨areaIndex (2,3,5),true,(722267/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[54, 13, 52],⟨areaIndex (2,4,8),true,(394927/1000000)⟩⟩, .regular ⟨.polynomial 24,[216, 14, 208],⟨areaIndex (2,5,7),true,(331749/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[58, 8, 208],⟨areaIndex (4,5,9),true,(208487/500000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (2,5,9),false,(291513/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(291513/500000)⟩, ⟨areaIndex (4,5,9),true,(208487/500000)⟩, ⟨areaIndex (2,5,7),true,(331749/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(394927/1000000)⟩, ⟨areaIndex (2,3,5),true,(722267/1000000)⟩, ⟨areaIndex (1,5,7),true,(316773/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(340189/1000000)⟩, ⟨areaIndex (0,5,7),true,(10457/31250)⟩, ⟨areaIndex (0,4,5),true,(16089/40000)⟩,
   ⟨areaIndex (0,1,4),true,(31987/62500)⟩, ⟨areaIndex (4,7,9),true,(97677/1000000)⟩, ⟨areaIndex (1,3,7),true,(9057/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(16089/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[209, 12, 242, 16, 9, 37, 219],⟨areaIndex (4,5,7),true,(9197/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[209, 232, 16, 17, 250, 207],⟨areaIndex (0,2,7),false,(557589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[210, 233, 17, 18, 248, 189],⟨areaIndex (2,4,7),true,(121467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[211, 234, 18, 19, 3, 30, 198],⟨areaIndex (2,5,7),false,(248623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[211, 57, 246, 51, 244, 8, 55],⟨areaIndex (4,7,8),true,(128757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[208, 25, 27, 245, 247, 223, 22],⟨areaIndex (3,7,8),true,(53399/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[204, 23, 12, 18, 241, 231, 32],⟨areaIndex (2,7,9),true,(97653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[204, 6, 13, 238, 204],⟨areaIndex (1,5,7),false,(139663/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[205, 7, 14, 239, 33, 235, 13],⟨areaIndex (2,3,7),true,(18641/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[206, 29, 30, 16, 244, 231, 35],⟨areaIndex (2,8,9),true,(10527/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[52, 5, 29, 241, 34, 226, 38],⟨areaIndex (3,7,9),true,(142279/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(142279/1000000)⟩, ⟨areaIndex (2,8,9),true,(10527/100000)⟩, ⟨areaIndex (2,3,7),true,(18641/100000)⟩,
   ⟨areaIndex (1,5,7),false,(139663/250000)⟩, ⟨areaIndex (2,7,9),true,(97653/1000000)⟩, ⟨areaIndex (3,7,8),true,(53399/500000)⟩,
   ⟨areaIndex (4,7,8),true,(128757/1000000)⟩, ⟨areaIndex (2,5,7),false,(248623/500000)⟩, ⟨areaIndex (2,4,7),true,(121467/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(557589/1000000)⟩, ⟨areaIndex (4,5,7),true,(9197/40000)⟩, ⟨areaIndex (0,2,5),true,(16089/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 223, 30, 32, 245, 230, 229],⟨areaIndex (3,4,8),true,(25437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, true⟩,[174, 29, 15, 3, 199, 246, 209],⟨areaIndex (1,4,7),false,(54121/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[175, 30, 16, 4, 175],⟨areaIndex (2,3,7),false,(367129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[176, 31, 17, 5, 241, 209],⟨areaIndex (2,4,7),false,(78381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, true⟩,[56, 9, 33, 6, 217, 58],⟨areaIndex (1,2,7),false,(6853/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[211, 15, 19, 13, 262, 16],⟨areaIndex (0,2,7),true,(65519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[212, 37, 237, 21, 44, 54],⟨areaIndex (1,5,8),true,(52433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[14, 230, 36, 238, 18, 26],⟨areaIndex (0,5,8),true,(34453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[15, 231, 37, 239, 219, 3],⟨areaIndex (1,2,8),false,(588193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[16, 232, 38, 240, 207, 217, 7],⟨areaIndex (1,4,8),false,(143883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[17, 233, 39, 241, 183, 7],⟨areaIndex (2,3,8),false,(79549/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[18, 234, 40, 242, 27, 39],⟨areaIndex (3,5,8),true,(17401/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(17401/100000)⟩, ⟨areaIndex (2,3,8),false,(79549/125000)⟩, ⟨areaIndex (1,4,8),false,(143883/250000)⟩,
   ⟨areaIndex (1,2,8),false,(588193/1000000)⟩, ⟨areaIndex (0,5,8),true,(34453/250000)⟩, ⟨areaIndex (1,5,8),true,(52433/500000)⟩,
   ⟨areaIndex (0,2,7),true,(65519/200000)⟩, ⟨areaIndex (1,2,7),false,(6853/12500)⟩, ⟨areaIndex (2,4,7),false,(78381/250000)⟩,
   ⟨areaIndex (2,3,7),false,(367129/1000000)⟩, ⟨areaIndex (1,4,7),false,(54121/200000)⟩, ⟨areaIndex (3,4,8),true,(25437/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[19, 235, 41, 243, 59, 22],⟨areaIndex (4,5,8),true,(7167/40000)⟩⟩, .regular ⟨.polynomial 57,[18, 236],⟨areaIndex (1,3,5),true,(88331/125000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 237],⟨areaIndex (1,4,5),true,(728607/1000000)⟩⟩, .regular ⟨.polynomial 50,[21, 238],⟨areaIndex (2,4,5),true,(728607/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[41, 8, 4],⟨areaIndex (0,3,5),true,(446771/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 41, 240],⟨areaIndex (0,5,7),true,(42453/125000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 48, 241],⟨areaIndex (1,5,7),true,(316829/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 33, 47],⟨areaIndex (2,3,5),true,(726281/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[226, 251, 7],⟨areaIndex (2,4,8),false,(304701/500000)⟩⟩, .regular ⟨.polynomial 60,[49, 21, 243],⟨areaIndex (3,5,9),true,(443401/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 22, 243],⟨areaIndex (3,8,9),true,(342077/1000000)⟩⟩, .regular ⟨.polynomial 38,[283, 7, 34, 221, 240],⟨areaIndex (1,2,5),true,(14247/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(14247/100000)⟩, ⟨areaIndex (3,8,9),true,(342077/1000000)⟩, ⟨areaIndex (3,5,9),true,(443401/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(304701/500000)⟩, ⟨areaIndex (2,3,5),true,(726281/1000000)⟩, ⟨areaIndex (1,5,7),true,(316829/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(42453/125000)⟩, ⟨areaIndex (0,3,5),true,(446771/1000000)⟩, ⟨areaIndex (2,4,5),true,(728607/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(728607/1000000)⟩, ⟨areaIndex (1,3,5),true,(88331/125000)⟩, ⟨areaIndex (4,5,8),true,(7167/40000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 61,[35, 28, 223, 38, 33],⟨areaIndex (2,5,9),true,(25731/200000)⟩⟩, .regular ⟨.polynomial 6,[1, 261, 271, 5, 37],⟨areaIndex (1,2,3),true,(8661/62500)⟩⟩,
   .regular ⟨.polynomial 62,[0, 4, 12, 262, 199],⟨areaIndex (1,3,9),true,(140201/1000000)⟩⟩, .regular ⟨.polynomial 52,[284, 26, 278, 265, 6],⟨areaIndex (0,3,4),true,(138831/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[39, 251, 10, 259, 35],⟨areaIndex (0,5,8),true,(34687/250000)⟩⟩, .regular ⟨.polynomial 42,[5, 16, 14, 260, 235],⟨areaIndex (1,5,8),true,(52909/500000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 253, 261, 40, 37],⟨areaIndex (4,5,8),true,(89637/500000)⟩⟩, .regular ⟨.polynomial 53,[12, 282, 254, 52, 1, 57, 245],⟨areaIndex (1,7,8),true,(60899/500000)⟩⟩,
   .regular ⟨.polynomial 12,[46, 283, 255, 289, 263, 58, 246],⟨areaIndex (2,7,8),true,(146211/1000000)⟩⟩, .regular ⟨.polynomial 14,[16, 275, 15, 278, 286, 18, 252],⟨areaIndex (3,5,7),true,(211969/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 48, 276, 45, 60, 10, 240],⟨areaIndex (0,1,7),true,(52333/200000)⟩⟩, .regular ⟨.polynomial 45,[7, 49, 264, 46, 288, 19, 208],⟨areaIndex (0,4,7),true,(16673/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(16673/100000)⟩, ⟨areaIndex (0,1,7),true,(52333/200000)⟩, ⟨areaIndex (3,5,7),true,(211969/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(146211/1000000)⟩, ⟨areaIndex (1,7,8),true,(60899/500000)⟩, ⟨areaIndex (4,5,8),true,(89637/500000)⟩,
   ⟨areaIndex (1,5,8),true,(52909/500000)⟩, ⟨areaIndex (0,5,8),true,(34687/250000)⟩, ⟨areaIndex (0,3,4),true,(138831/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(140201/1000000)⟩, ⟨areaIndex (1,2,3),true,(8661/62500)⟩, ⟨areaIndex (2,5,9),true,(25731/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[8, 267, 35, 47, 287, 16, 242],⟨areaIndex (0,3,8),true,(68843/500000)⟩⟩, .regular ⟨.polynomial 46,[1, 268, 43, 48, 288, 51, 243],⟨areaIndex (0,7,8),true,(27833/250000)⟩⟩,
   .regular ⟨.polynomial 18,[283, 52, 267, 14, 280, 18, 244],⟨areaIndex (1,3,7),true,(7321/50000)⟩⟩, .regular ⟨.polynomial 54,[16, 47, 40, 268, 275, 45, 28],⟨areaIndex (4,7,9),true,(99491/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 4, 282],⟨areaIndex (0,1,4),true,(104279/200000)⟩⟩, .regular ⟨.polynomial 22,[292, 12, 10],⟨areaIndex (0,4,5),true,(205511/500000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 4, 265],⟨areaIndex (0,5,7),true,(8577/25000)⟩⟩, .regular ⟨.polynomial 63,[38, 285, 39],⟨areaIndex (1,2,4),false,(192191/250000)⟩⟩,
   .regular ⟨.polynomial 64,[39, 47, 58],⟨areaIndex (1,2,5),false,(775143/1000000)⟩⟩, .regular ⟨.polynomial 48,[287, 13, 51],⟨areaIndex (1,4,8),true,(68711/200000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 14, 269],⟨areaIndex (1,5,7),true,(40077/125000)⟩⟩, .regular ⟨.polynomial 55,[49, 61, 13],⟨areaIndex (2,3,5),true,(45633/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(45633/62500)⟩, ⟨areaIndex (1,5,7),true,(40077/125000)⟩, ⟨areaIndex (1,4,8),true,(68711/200000)⟩,
   ⟨areaIndex (1,2,5),false,(775143/1000000)⟩, ⟨areaIndex (1,2,4),false,(192191/250000)⟩, ⟨areaIndex (0,5,7),true,(8577/25000)⟩,
   ⟨areaIndex (0,4,5),true,(205511/500000)⟩, ⟨areaIndex (0,1,4),true,(104279/200000)⟩, ⟨areaIndex (4,7,9),true,(99491/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(7321/50000)⟩, ⟨areaIndex (0,7,8),true,(27833/250000)⟩, ⟨areaIndex (0,3,8),true,(68843/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[56, 15, 54],⟨areaIndex (2,4,8),true,(79287/200000)⟩⟩, .regular ⟨.polynomial 24,[280, 16, 272],⟨areaIndex (2,5,7),true,(332211/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 10, 272],⟨areaIndex (4,5,9),true,(26401/62500)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (2,5,9),false,(36099/62500)⟩⟩,
   .regular ⟨.polynomial 28,[10],⟨areaIndex (0,2,5),true,(205511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[273, 14, 306, 18, 11, 38, 283],⟨areaIndex (4,5,7),true,(232303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[273, 296, 18, 19, 314, 271],⟨areaIndex (0,2,7),false,(555127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[274, 297, 19, 20, 312, 253],⟨areaIndex (2,4,7),true,(121831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[275, 298, 20, 21, 3, 32, 262],⟨areaIndex (2,5,7),false,(30817/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[275, 59, 310, 51, 308, 8, 56],⟨areaIndex (4,7,8),true,(128971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[272, 27, 29, 309, 311, 287, 24],⟨areaIndex (3,7,8),true,(107259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[268, 25, 12, 20, 305, 295, 34],⟨areaIndex (2,7,9),true,(3071/31250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(3071/31250)⟩, ⟨areaIndex (3,7,8),true,(107259/1000000)⟩, ⟨areaIndex (4,7,8),true,(128971/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(30817/62500)⟩, ⟨areaIndex (2,4,7),true,(121831/1000000)⟩, ⟨areaIndex (0,2,7),false,(555127/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(232303/1000000)⟩, ⟨areaIndex (0,2,5),true,(205511/500000)⟩, ⟨areaIndex (2,5,9),false,(36099/62500)⟩,
   ⟨areaIndex (4,5,9),true,(26401/62500)⟩, ⟨areaIndex (2,5,7),true,(332211/1000000)⟩, ⟨areaIndex (2,4,8),true,(79287/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[268, 6, 13, 302, 268],⟨areaIndex (1,5,7),false,(278137/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[269, 7, 14, 303, 35, 299, 13],⟨areaIndex (2,3,7),true,(188263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[270, 31, 32, 16, 308, 295, 37],⟨areaIndex (2,8,9),true,(53447/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[53, 5, 31, 305, 36, 290, 40],⟨areaIndex (3,7,9),true,(5753/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 287, 32, 34, 309, 294, 293],⟨areaIndex (3,4,8),true,(50893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, true⟩,[238, 31, 15, 3, 263, 310, 273],⟨areaIndex (1,4,7),false,(265733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[239, 32, 16, 4, 239],⟨areaIndex (2,3,7),false,(18141/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[240, 33, 17, 5, 305, 273],⟨areaIndex (2,4,7),false,(12371/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[241, 34, 18, 6, 241],⟨areaIndex (3,5,7),false,(193263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, true⟩,[58, 10, 36, 7, 282, 60],⟨areaIndex (1,2,7),false,(545731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[276, 16, 20, 14, 327, 17],⟨areaIndex (0,2,7),true,(82339/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[277, 40, 302, 22, 47, 56],⟨areaIndex (1,5,8),true,(52917/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(52917/500000)⟩, ⟨areaIndex (0,2,7),true,(82339/250000)⟩, ⟨areaIndex (1,2,7),false,(545731/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(193263/500000)⟩, ⟨areaIndex (2,4,7),false,(12371/40000)⟩, ⟨areaIndex (2,3,7),false,(18141/50000)⟩,
   ⟨areaIndex (1,4,7),false,(265733/1000000)⟩, ⟨areaIndex (3,4,8),true,(50893/500000)⟩, ⟨areaIndex (3,7,9),true,(5753/40000)⟩,
   ⟨areaIndex (2,8,9),true,(53447/500000)⟩, ⟨areaIndex (2,3,7),true,(188263/1000000)⟩, ⟨areaIndex (1,5,7),false,(278137/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[15, 295, 39, 303, 19, 29],⟨areaIndex (0,5,8),true,(142233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[16, 296, 40, 304, 28, 3],⟨areaIndex (1,2,8),false,(585671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[17, 297, 41, 305, 272, 282, 8],⟨areaIndex (1,4,8),false,(286011/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[18, 298, 42, 306, 248, 8],⟨areaIndex (2,3,8),false,(79161/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[19, 299, 43, 307, 28, 42],⟨areaIndex (3,5,8),true,(44423/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[20, 300, 44, 308, 61, 23],⟨areaIndex (4,5,8),true,(4531/25000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 301],⟨areaIndex (1,3,5),true,(707109/1000000)⟩⟩, .regular ⟨.polynomial 30,[21, 302],⟨areaIndex (1,4,5),true,(728821/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 303],⟨areaIndex (2,4,5),true,(728821/1000000)⟩⟩, .regular ⟨.polynomial 33,[44, 8, 4],⟨areaIndex (0,3,5),true,(457611/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 44, 305],⟨areaIndex (0,5,7),true,(69313/200000)⟩⟩, .regular ⟨.polynomial 58,[11, 51, 306],⟨areaIndex (1,5,7),true,(40079/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(40079/125000)⟩, ⟨areaIndex (0,5,7),true,(69313/200000)⟩, ⟨areaIndex (0,3,5),true,(457611/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(728821/1000000)⟩, ⟨areaIndex (1,4,5),true,(728821/1000000)⟩, ⟨areaIndex (1,3,5),true,(707109/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(4531/25000)⟩, ⟨areaIndex (3,5,8),true,(44423/250000)⟩, ⟨areaIndex (2,3,8),false,(79161/125000)⟩,
   ⟨areaIndex (1,4,8),false,(286011/500000)⟩, ⟨areaIndex (1,2,8),false,(585671/1000000)⟩, ⟨areaIndex (0,5,8),true,(142233/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 59,[22, 34, 50],⟨areaIndex (2,3,5),true,(732443/1000000)⟩⟩, .regular ⟨.polynomial 35,[291, 316, 7],⟨areaIndex (2,4,8),false,(607337/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[52, 22, 308],⟨areaIndex (3,5,9),true,(224397/500000)⟩⟩, .regular ⟨.polynomial 36,[28, 23, 308],⟨areaIndex (3,8,9),true,(86021/250000)⟩⟩,
   .regular ⟨.polynomial 65,[348, 3, 35, 62, 306],⟨areaIndex (1,2,5),true,(144737/1000000)⟩⟩, .regular ⟨.polynomial 4,[349, 322, 346, 335, 45],⟨areaIndex (0,2,9),true,(49373/500000)⟩⟩,
   .regular ⟨.polynomial 61,[37, 30, 0, 40, 35],⟨areaIndex (2,5,9),true,(26371/200000)⟩⟩, .regular ⟨.polynomial 6,[2, 327, 337, 6, 39],⟨areaIndex (1,2,3),true,(141239/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[0, 5, 13, 328, 265],⟨areaIndex (1,3,9),true,(14239/100000)⟩⟩, .regular ⟨.polynomial 52,[350, 28, 344, 331, 7],⟨areaIndex (0,3,4),true,(139349/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[41, 317, 11, 325, 37],⟨areaIndex (0,5,8),true,(142891/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 17, 15, 326, 301],⟨areaIndex (1,5,8),true,(106641/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(106641/1000000)⟩, ⟨areaIndex (0,5,8),true,(142891/1000000)⟩, ⟨areaIndex (0,3,4),true,(139349/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(14239/100000)⟩, ⟨areaIndex (1,2,3),true,(141239/1000000)⟩, ⟨areaIndex (2,5,9),true,(26371/200000)⟩,
   ⟨areaIndex (0,2,9),true,(49373/500000)⟩, ⟨areaIndex (1,2,5),true,(144737/1000000)⟩, ⟨areaIndex (3,8,9),true,(86021/250000)⟩,
   ⟨areaIndex (3,5,9),true,(224397/500000)⟩, ⟨areaIndex (2,4,8),false,(607337/1000000)⟩, ⟨areaIndex (2,3,5),true,(732443/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 10,[15, 319, 327, 42, 39],⟨areaIndex (4,5,8),true,(1133/6250)⟩⟩, .regular ⟨.polynomial 43,[58, 320, 13, 38, 28],⟨areaIndex (1,7,8),true,(124203/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[48, 349, 321, 355, 329, 62, 312],⟨areaIndex (2,7,8),true,(146493/1000000)⟩⟩, .regular ⟨.polynomial 14,[17, 341, 16, 344, 352, 19, 318],⟨areaIndex (3,5,7),true,(214691/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 50, 342, 47, 64, 11, 306],⟨areaIndex (0,1,7),true,(133607/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 51, 330, 48, 354, 20, 274],⟨areaIndex (0,4,7),true,(83957/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 333, 37, 49, 353, 17, 308],⟨areaIndex (0,3,8),true,(139423/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 334, 45, 50, 354, 53, 309],⟨areaIndex (0,7,8),true,(11289/100000)⟩⟩,
   .regular ⟨.polynomial 18,[349, 54, 333, 15, 346, 19, 310],⟨areaIndex (1,3,7),true,(29477/200000)⟩⟩, .regular ⟨.polynomial 54,[17, 49, 42, 334, 341, 47, 29],⟨areaIndex (4,7,9),true,(100831/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 4, 348],⟨areaIndex (0,1,4),true,(8252/15625)⟩⟩, .regular ⟨.polynomial 22,[358, 12, 10],⟨areaIndex (0,4,5),true,(417171/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(417171/1000000)⟩, ⟨areaIndex (0,1,4),true,(8252/15625)⟩, ⟨areaIndex (4,7,9),true,(100831/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(29477/200000)⟩, ⟨areaIndex (0,7,8),true,(11289/100000)⟩, ⟨areaIndex (0,3,8),true,(139423/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(83957/500000)⟩, ⟨areaIndex (0,1,7),true,(133607/500000)⟩, ⟨areaIndex (3,5,7),true,(214691/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(146493/1000000)⟩, ⟨areaIndex (1,7,8),true,(124203/1000000)⟩, ⟨areaIndex (4,5,8),true,(1133/6250)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[13, 4, 331],⟨areaIndex (0,5,7),true,(348781/1000000)⟩⟩, .regular ⟨.polynomial 63,[39, 351, 41],⟨areaIndex (1,2,4),false,(381003/500000)⟩⟩,
   .regular ⟨.polynomial 64,[40, 49, 60],⟨areaIndex (1,2,5),false,(384897/500000)⟩⟩, .regular ⟨.polynomial 48,[353, 13, 53],⟨areaIndex (1,4,8),true,(173087/500000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 14, 335],⟨areaIndex (1,5,7),true,(80961/250000)⟩⟩, .regular ⟨.polynomial 55,[51, 63, 13],⟨areaIndex (2,3,5),true,(147033/200000)⟩⟩,
   .regular ⟨.polynomial 23,[58, 15, 56],⟨areaIndex (2,4,8),true,(79459/200000)⟩⟩, .regular ⟨.polynomial 24,[346, 16, 338],⟨areaIndex (2,5,7),true,(332493/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[62, 10, 338],⟨areaIndex (4,5,9),true,(213067/500000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (2,5,9),false,(286933/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10],⟨areaIndex (0,2,5),true,(417171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[339, 14, 372, 18, 11, 39, 349],⟨areaIndex (4,5,7),true,(233929/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(233929/1000000)⟩, ⟨areaIndex (0,2,5),true,(417171/1000000)⟩, ⟨areaIndex (2,5,9),false,(286933/500000)⟩,
   ⟨areaIndex (4,5,9),true,(213067/500000)⟩, ⟨areaIndex (2,5,7),true,(332493/1000000)⟩, ⟨areaIndex (2,4,8),true,(79459/200000)⟩,
   ⟨areaIndex (2,3,5),true,(147033/200000)⟩, ⟨areaIndex (1,5,7),true,(80961/250000)⟩, ⟨areaIndex (1,4,8),true,(173087/500000)⟩,
   ⟨areaIndex (1,2,5),false,(384897/500000)⟩, ⟨areaIndex (1,2,4),false,(381003/500000)⟩, ⟨areaIndex (0,5,7),true,(348781/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[339, 362, 18, 19, 380, 337],⟨areaIndex (0,2,7),false,(276793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[340, 363, 19, 20, 378, 319],⟨areaIndex (2,4,7),true,(61029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[341, 364, 20, 21, 3, 33, 328],⟨areaIndex (2,5,7),false,(490181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[341, 61, 376, 52, 374, 8, 58],⟨areaIndex (4,7,8),true,(16137/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[338, 27, 29, 375, 377, 353, 24],⟨areaIndex (3,7,8),true,(21517/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[334, 25, 12, 20, 371, 361, 34],⟨areaIndex (2,7,9),true,(98783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[334, 6, 13, 368, 334],⟨areaIndex (1,5,7),false,(69331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[335, 7, 14, 369, 35, 365, 13],⟨areaIndex (2,3,7),true,(189539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[336, 31, 32, 16, 374, 361, 37],⟨areaIndex (2,8,9),true,(108257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[54, 5, 31, 371, 36, 356, 41],⟨areaIndex (3,7,9),true,(18121/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 353, 32, 34, 375, 360, 359],⟨areaIndex (3,4,8),true,(101811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, true⟩,[304, 31, 15, 3, 329, 376, 339],⟨areaIndex (1,4,7),false,(4099/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(4099/15625)⟩, ⟨areaIndex (3,4,8),true,(101811/1000000)⟩, ⟨areaIndex (3,7,9),true,(18121/125000)⟩,
   ⟨areaIndex (2,8,9),true,(108257/1000000)⟩, ⟨areaIndex (2,3,7),true,(189539/1000000)⟩, ⟨areaIndex (1,5,7),false,(69331/125000)⟩,
   ⟨areaIndex (2,7,9),true,(98783/1000000)⟩, ⟨areaIndex (3,7,8),true,(21517/200000)⟩, ⟨areaIndex (4,7,8),true,(16137/125000)⟩,
   ⟨areaIndex (2,5,7),false,(490181/1000000)⟩, ⟨areaIndex (2,4,7),true,(61029/500000)⟩, ⟨areaIndex (0,2,7),false,(276793/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[305, 32, 16, 4, 305],⟨areaIndex (2,3,7),false,(44977/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[306, 33, 17, 5, 371, 339],⟨areaIndex (2,4,7),false,(306319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[307, 34, 18, 6, 307],⟨areaIndex (3,5,7),false,(48121/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, true⟩,[59, 10, 36, 7, 348, 61],⟨areaIndex (1,2,7),false,(543679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[342, 16, 20, 14, 393, 17],⟨areaIndex (0,2,7),true,(20659/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[343, 40, 368, 22, 48, 57],⟨areaIndex (1,5,8),true,(106647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[15, 361, 39, 369, 19, 29],⟨areaIndex (0,5,8),true,(3633/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[16, 362, 40, 370, 28, 3],⟨areaIndex (1,2,8),false,(116169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[17, 363, 41, 371, 338, 348, 8],⟨areaIndex (1,4,8),false,(35597/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[18, 364, 42, 372, 314, 8],⟨areaIndex (2,3,8),false,(9861/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[19, 365, 43, 373, 348, 8],⟨areaIndex (2,4,8),false,(302589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[20, 366, 44, 374, 29, 43],⟨areaIndex (3,5,8),true,(45053/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(45053/250000)⟩, ⟨areaIndex (2,4,8),false,(302589/500000)⟩, ⟨areaIndex (2,3,8),false,(9861/15625)⟩,
   ⟨areaIndex (1,4,8),false,(35597/62500)⟩, ⟨areaIndex (1,2,8),false,(116169/200000)⟩, ⟨areaIndex (0,5,8),true,(3633/25000)⟩,
   ⟨areaIndex (1,5,8),true,(106647/1000000)⟩, ⟨areaIndex (0,2,7),true,(20659/62500)⟩, ⟨areaIndex (1,2,7),false,(543679/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(48121/125000)⟩, ⟨areaIndex (2,4,7),false,(306319/1000000)⟩, ⟨areaIndex (2,3,7),false,(44977/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[21, 367, 45, 375, 63, 24],⟨areaIndex (4,5,8),true,(91329/500000)⟩⟩, .regular ⟨.polynomial 57,[20, 368],⟨areaIndex (1,3,5),true,(141487/200000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 369],⟨areaIndex (1,4,5),true,(364473/500000)⟩⟩, .regular ⟨.polynomial 50,[23, 370],⟨areaIndex (2,4,5),true,(364473/500000)⟩⟩,
   .regular ⟨.polynomial 33,[45, 9, 4],⟨areaIndex (0,3,5),true,(92991/200000)⟩⟩, .regular ⟨.polynomial 34,[10, 45, 372],⟨areaIndex (0,5,7),true,(35121/100000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 52, 373],⟨areaIndex (1,5,7),true,(6477/20000)⟩⟩, .regular ⟨.polynomial 59,[23, 35, 51],⟨areaIndex (2,3,5),true,(736723/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[52, 22, 374],⟨areaIndex (3,5,9),true,(452659/1000000)⟩⟩, .regular ⟨.polynomial 36,[28, 23, 374],⟨areaIndex (3,8,9),true,(345553/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[414, 2, 35, 62, 372],⟨areaIndex (1,2,5),true,(147469/1000000)⟩⟩, .regular ⟨.polynomial 4,[415, 388, 412, 401, 45],⟨areaIndex (0,2,9),true,(49811/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(49811/500000)⟩, ⟨areaIndex (1,2,5),true,(147469/1000000)⟩, ⟨areaIndex (3,8,9),true,(345553/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(452659/1000000)⟩, ⟨areaIndex (2,3,5),true,(736723/1000000)⟩, ⟨areaIndex (1,5,7),true,(6477/20000)⟩,
   ⟨areaIndex (0,5,7),true,(35121/100000)⟩, ⟨areaIndex (0,3,5),true,(92991/200000)⟩, ⟨areaIndex (2,4,5),true,(364473/500000)⟩,
   ⟨areaIndex (1,4,5),true,(364473/500000)⟩, ⟨areaIndex (1,3,5),true,(141487/200000)⟩, ⟨areaIndex (4,5,8),true,(91329/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 61,[37, 30, 0, 40, 35],⟨areaIndex (2,5,9),true,(5371/40000)⟩⟩, .regular ⟨.polynomial 6,[2, 393, 403, 5, 39],⟨areaIndex (1,2,3),true,(143291/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[0, 5, 12, 394, 331],⟨areaIndex (1,3,9),true,(2881/20000)⟩⟩, .regular ⟨.polynomial 52,[416, 28, 410, 397, 16],⟨areaIndex (0,3,4),true,(34969/250000)⟩⟩,
   .regular ⟨.polynomial 40,[41, 383, 10, 391, 37],⟨areaIndex (0,5,8),true,(145781/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 16, 14, 392, 367],⟨areaIndex (1,5,8),true,(107453/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 385, 393, 42, 39],⟨areaIndex (4,5,8),true,(91341/500000)⟩⟩, .regular ⟨.polynomial 43,[58, 386, 12, 38, 28],⟨areaIndex (1,7,8),true,(126109/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[48, 415, 387, 421, 395, 62, 378],⟨areaIndex (2,7,8),true,(146669/1000000)⟩⟩, .regular ⟨.polynomial 14,[16, 407, 15, 410, 418, 18, 384],⟨areaIndex (3,5,7),true,(216521/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 50, 408, 47, 64, 11, 372],⟨areaIndex (0,1,7),true,(67821/250000)⟩⟩, .regular ⟨.polynomial 45,[7, 51, 396, 48, 420, 19, 340],⟨areaIndex (0,4,7),true,(84397/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(84397/500000)⟩, ⟨areaIndex (0,1,7),true,(67821/250000)⟩, ⟨areaIndex (3,5,7),true,(216521/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(146669/1000000)⟩, ⟨areaIndex (1,7,8),true,(126109/1000000)⟩, ⟨areaIndex (4,5,8),true,(91341/500000)⟩,
   ⟨areaIndex (1,5,8),true,(107453/1000000)⟩, ⟨areaIndex (0,5,8),true,(145781/1000000)⟩, ⟨areaIndex (0,3,4),true,(34969/250000)⟩,
   ⟨areaIndex (1,3,9),true,(2881/20000)⟩, ⟨areaIndex (1,2,3),true,(143291/1000000)⟩, ⟨areaIndex (2,5,9),true,(5371/40000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 17,[8, 399, 37, 49, 419, 16, 374],⟨areaIndex (0,3,8),true,(35163/250000)⟩⟩, .regular ⟨.polynomial 46,[1, 400, 45, 50, 420, 53, 375],⟨areaIndex (0,7,8),true,(113971/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[415, 54, 399, 15, 412, 18, 376],⟨areaIndex (1,3,7),true,(37043/250000)⟩⟩, .regular ⟨.polynomial 54,[17, 49, 42, 400, 407, 47, 29],⟨areaIndex (4,7,9),true,(101807/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 4, 414],⟨areaIndex (0,1,4),true,(266539/500000)⟩⟩, .regular ⟨.polynomial 22,[424, 12, 10],⟨areaIndex (0,4,5),true,(421463/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 4, 397],⟨areaIndex (0,5,7),true,(22047/62500)⟩⟩, .regular ⟨.polynomial 63,[39, 417, 41],⟨areaIndex (1,2,4),false,(378499/500000)⟩⟩,
   .regular ⟨.polynomial 48,[418, 12, 52],⟨areaIndex (1,4,8),true,(69641/200000)⟩⟩, .regular ⟨.polynomial 49,[15, 13, 400],⟨areaIndex (1,5,7),true,(163281/500000)⟩⟩,
   .regular ⟨.polynomial 55,[50, 62, 12],⟨areaIndex (2,3,5),true,(738553/1000000)⟩⟩, .regular ⟨.polynomial 23,[57, 14, 55],⟨areaIndex (2,4,8),true,(397823/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(397823/1000000)⟩, ⟨areaIndex (2,3,5),true,(738553/1000000)⟩, ⟨areaIndex (1,5,7),true,(163281/500000)⟩,
   ⟨areaIndex (1,4,8),true,(69641/200000)⟩, ⟨areaIndex (1,2,4),false,(378499/500000)⟩, ⟨areaIndex (0,5,7),true,(22047/62500)⟩,
   ⟨areaIndex (0,4,5),true,(421463/1000000)⟩, ⟨areaIndex (0,1,4),true,(266539/500000)⟩, ⟨areaIndex (4,7,9),true,(101807/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(37043/250000)⟩, ⟨areaIndex (0,7,8),true,(113971/1000000)⟩, ⟨areaIndex (0,3,8),true,(35163/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 24,[411, 15, 403],⟨areaIndex (2,5,7),true,(332669/1000000)⟩⟩, .regular ⟨.polynomial 26,[61, 9, 403],⟨areaIndex (4,5,9),true,(6699/15625)⟩⟩,
   .regular ⟨.polynomial 27,[0],⟨areaIndex (2,5,9),false,(8926/15625)⟩⟩, .regular ⟨.polynomial 28,[9],⟨areaIndex (0,2,5),true,(421463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[404, 13, 437, 17, 10, 37, 414],⟨areaIndex (4,5,7),true,(235119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[404, 427, 17, 18, 445, 402],⟨areaIndex (0,2,7),false,(552441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[405, 428, 18, 19, 443, 384],⟨areaIndex (2,4,7),true,(122227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[406, 429, 19, 20, 3, 32, 393],⟨areaIndex (2,5,7),false,(243913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[406, 60, 441, 51, 439, 8, 57],⟨areaIndex (4,7,8),true,(5167/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[403, 26, 28, 440, 442, 418, 23],⟨areaIndex (3,7,8),true,(21561/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[399, 24, 12, 19, 436, 426, 33],⟨areaIndex (2,7,9),true,(12397/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[399, 6, 13, 433, 399],⟨areaIndex (1,5,7),false,(276729/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(276729/500000)⟩, ⟨areaIndex (2,7,9),true,(12397/125000)⟩, ⟨areaIndex (3,7,8),true,(21561/200000)⟩,
   ⟨areaIndex (4,7,8),true,(5167/40000)⟩, ⟨areaIndex (2,5,7),false,(243913/500000)⟩, ⟨areaIndex (2,4,7),true,(122227/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(552441/1000000)⟩, ⟨areaIndex (4,5,7),true,(235119/1000000)⟩, ⟨areaIndex (0,2,5),true,(421463/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(8926/15625)⟩, ⟨areaIndex (4,5,9),true,(6699/15625)⟩, ⟨areaIndex (2,5,7),true,(332669/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[400, 7, 14, 434, 34, 430, 13],⟨areaIndex (2,3,7),true,(95237/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[401, 30, 31, 16, 439, 426, 36],⟨areaIndex (2,8,9),true,(54651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[53, 5, 30, 436, 35, 421, 40],⟨areaIndex (3,7,9),true,(18227/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 418, 31, 33, 440, 425, 424],⟨areaIndex (3,4,8),true,(10183/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, true⟩,[369, 30, 15, 3, 394, 441, 404],⟨areaIndex (1,4,7),false,(65017/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[370, 31, 16, 4, 370],⟨areaIndex (2,3,7),false,(35781/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[371, 32, 17, 5, 436, 404],⟨areaIndex (2,4,7),false,(152173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[372, 33, 18, 6, 372],⟨areaIndex (3,5,7),false,(383857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, true⟩,[58, 10, 35, 7, 413, 60],⟨areaIndex (1,2,7),false,(5413/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[407, 16, 20, 14, 458, 17],⟨areaIndex (0,2,7),true,(82841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[408, 39, 433, 22, 47, 55],⟨areaIndex (1,5,8),true,(107457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[15, 426, 38, 434, 19, 28],⟨areaIndex (0,5,8),true,(147597/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(147597/1000000)⟩, ⟨areaIndex (1,5,8),true,(107457/1000000)⟩, ⟨areaIndex (0,2,7),true,(82841/250000)⟩,
   ⟨areaIndex (1,2,7),false,(5413/10000)⟩, ⟨areaIndex (3,5,7),false,(383857/1000000)⟩, ⟨areaIndex (2,4,7),false,(152173/500000)⟩,
   ⟨areaIndex (2,3,7),false,(35781/100000)⟩, ⟨areaIndex (1,4,7),false,(65017/250000)⟩, ⟨areaIndex (3,4,8),true,(10183/100000)⟩,
   ⟨areaIndex (3,7,9),true,(18227/125000)⟩, ⟨areaIndex (2,8,9),true,(54651/500000)⟩, ⟨areaIndex (2,3,7),true,(95237/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[16, 427, 39, 435, 402, 412, 7],⟨areaIndex (1,4,8),false,(567613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[17, 428, 40, 436, 378, 7],⟨areaIndex (2,3,8),false,(62939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[18, 429, 41, 437, 412, 7],⟨areaIndex (2,4,8),false,(150867/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[19, 430, 42, 438, 28, 41],⟨areaIndex (3,5,8),true,(45519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[20, 431, 43, 439, 60, 23],⟨areaIndex (4,5,8),true,(183791/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 432],⟨areaIndex (1,3,5),true,(141531/200000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 433],⟨areaIndex (1,4,5),true,(29161/40000)⟩⟩, .regular ⟨.polynomial 50,[22, 434],⟨areaIndex (2,4,5),true,(29161/40000)⟩⟩,
   .regular ⟨.polynomial 33,[43, 8, 4],⟨areaIndex (0,3,5),true,(18813/40000)⟩⟩, .regular ⟨.polynomial 34,[9, 43, 436],⟨areaIndex (0,5,7),true,(44321/125000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 50, 437],⟨areaIndex (1,5,7),true,(163283/500000)⟩⟩, .regular ⟨.polynomial 59,[22, 34, 49],⟨areaIndex (2,3,5),true,(46229/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(46229/62500)⟩, ⟨areaIndex (1,5,7),true,(163283/500000)⟩, ⟨areaIndex (0,5,7),true,(44321/125000)⟩,
   ⟨areaIndex (0,3,5),true,(18813/40000)⟩, ⟨areaIndex (2,4,5),true,(29161/40000)⟩, ⟨areaIndex (1,4,5),true,(29161/40000)⟩,
   ⟨areaIndex (1,3,5),true,(141531/200000)⟩, ⟨areaIndex (4,5,8),true,(183791/1000000)⟩, ⟨areaIndex (3,5,8),true,(45519/250000)⟩,
   ⟨areaIndex (2,4,8),false,(150867/250000)⟩, ⟨areaIndex (2,3,8),false,(62939/100000)⟩, ⟨areaIndex (1,4,8),false,(567613/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 60,[50, 21, 438],⟨areaIndex (3,5,9),true,(455337/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 22, 438],⟨areaIndex (3,8,9),true,(346621/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[478, 2, 34, 60, 436],⟨areaIndex (1,2,5),true,(9343/62500)⟩⟩, .regular ⟨.polynomial 4,[479, 452, 476, 465, 43],⟨areaIndex (0,2,9),true,(100281/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[36, 29, 0, 39, 34],⟨areaIndex (2,5,9),true,(136049/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 457, 467, 5, 38],⟨areaIndex (1,2,3),true,(144751/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[0, 5, 12, 458, 395],⟨areaIndex (1,3,9),true,(36307/250000)⟩⟩, .regular ⟨.polynomial 52,[480, 27, 474, 461, 16],⟨areaIndex (0,3,4),true,(28059/200000)⟩⟩,
   .regular ⟨.polynomial 40,[40, 447, 10, 455, 36],⟨areaIndex (0,5,8),true,(147943/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 16, 14, 456, 431],⟨areaIndex (1,5,8),true,(13509/125000)⟩⟩,
   .regular ⟨.polynomial 66,[10, 449, 457, 60, 38],⟨areaIndex (3,5,8),true,(11393/62500)⟩⟩, .regular ⟨.polynomial 10,[15, 450, 458, 42, 39],⟨areaIndex (4,5,8),true,(91903/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(91903/500000)⟩, ⟨areaIndex (3,5,8),true,(11393/62500)⟩, ⟨areaIndex (1,5,8),true,(13509/125000)⟩,
   ⟨areaIndex (0,5,8),true,(147943/1000000)⟩, ⟨areaIndex (0,3,4),true,(28059/200000)⟩, ⟨areaIndex (1,3,9),true,(36307/250000)⟩,
   ⟨areaIndex (1,2,3),true,(144751/1000000)⟩, ⟨areaIndex (2,5,9),true,(136049/1000000)⟩, ⟨areaIndex (0,2,9),true,(100281/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(9343/62500)⟩, ⟨areaIndex (3,8,9),true,(346621/1000000)⟩, ⟨areaIndex (3,5,9),true,(455337/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 43,[57, 451, 13, 38, 28],⟨areaIndex (1,7,8),true,(127613/1000000)⟩⟩, .regular ⟨.polynomial 12,[48, 480, 452, 486, 460, 61, 443],⟨areaIndex (2,7,8),true,(29359/200000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 472, 16, 475, 483, 19, 449],⟨areaIndex (3,5,7),true,(4357/20000)⟩⟩, .regular ⟨.polynomial 16,[58, 50, 473, 47, 63, 12, 437],⟨areaIndex (0,1,7),true,(68561/250000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 51, 461, 48, 485, 20, 405],⟨areaIndex (0,4,7),true,(169423/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 464, 37, 49, 484, 17, 439],⟨areaIndex (0,3,8),true,(17689/125000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 465, 45, 50, 485, 53, 440],⟨areaIndex (0,7,8),true,(57361/500000)⟩⟩, .regular ⟨.polynomial 18,[480, 54, 464, 16, 477, 19, 441],⟨areaIndex (1,3,7),true,(37181/250000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 49, 42, 465, 472, 47, 30],⟨areaIndex (4,7,9),true,(102551/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 4, 479],⟨areaIndex (0,1,4),true,(536667/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[489, 13, 10],⟨areaIndex (0,4,5),true,(424749/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 4, 462],⟨areaIndex (0,5,7),true,(71133/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(71133/200000)⟩, ⟨areaIndex (0,4,5),true,(424749/1000000)⟩, ⟨areaIndex (0,1,4),true,(536667/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(102551/1000000)⟩, ⟨areaIndex (1,3,7),true,(37181/250000)⟩, ⟨areaIndex (0,7,8),true,(57361/500000)⟩,
   ⟨areaIndex (0,3,8),true,(17689/125000)⟩, ⟨areaIndex (0,4,7),true,(169423/1000000)⟩, ⟨areaIndex (0,1,7),true,(68561/250000)⟩,
   ⟨areaIndex (3,5,7),true,(4357/20000)⟩, ⟨areaIndex (2,7,8),true,(29359/200000)⟩, ⟨areaIndex (1,7,8),true,(127613/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 63,[39, 482, 41],⟨areaIndex (1,2,4),false,(376323/500000)⟩⟩, .regular ⟨.polynomial 48,[483, 12, 52],⟨areaIndex (1,4,8),true,(87447/250000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 13, 465],⟨areaIndex (1,5,7),true,(65737/200000)⟩⟩, .regular ⟨.polynomial 55,[50, 62, 12],⟨areaIndex (2,3,5),true,(740993/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[51, 14, 54],⟨areaIndex (2,3,8),true,(222537/500000)⟩⟩, .regular ⟨.polynomial 23,[58, 15, 56],⟨areaIndex (2,4,8),true,(398197/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[477, 16, 469],⟨areaIndex (2,5,7),true,(66559/200000)⟩⟩, .regular ⟨.polynomial 26,[62, 10, 469],⟨areaIndex (4,5,9),true,(43067/100000)⟩⟩,
   .regular ⟨.polynomial 27,[0],⟨areaIndex (2,5,9),false,(56933/100000)⟩⟩, .regular ⟨.polynomial 28,[10],⟨areaIndex (0,2,5),true,(424749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[470, 14, 503, 18, 11, 39, 480],⟨areaIndex (4,5,7),true,(236011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[470, 493, 18, 19, 511, 468],⟨areaIndex (0,2,7),false,(551623/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(551623/1000000)⟩, ⟨areaIndex (4,5,7),true,(236011/1000000)⟩, ⟨areaIndex (0,2,5),true,(424749/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(56933/100000)⟩, ⟨areaIndex (4,5,9),true,(43067/100000)⟩, ⟨areaIndex (2,5,7),true,(66559/200000)⟩,
   ⟨areaIndex (2,4,8),true,(398197/1000000)⟩, ⟨areaIndex (2,3,8),true,(222537/500000)⟩, ⟨areaIndex (2,3,5),true,(740993/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(65737/200000)⟩, ⟨areaIndex (1,4,8),true,(87447/250000)⟩, ⟨areaIndex (1,2,4),false,(376323/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[471, 494, 19, 20, 509, 450],⟨areaIndex (2,4,7),true,(30587/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[472, 495, 20, 21, 3, 34, 459],⟨areaIndex (2,5,7),false,(486097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[472, 61, 507, 52, 505, 8, 58],⟨areaIndex (4,7,8),true,(129231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[469, 27, 30, 506, 508, 484, 24],⟨areaIndex (3,7,8),true,(26991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[465, 25, 13, 20, 502, 492, 35],⟨areaIndex (2,7,9),true,(19893/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[465, 6, 14, 499, 465],⟨areaIndex (1,5,7),false,(276283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[466, 7, 15, 500, 36, 496, 14],⟨areaIndex (2,3,7),true,(47787/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[467, 31, 33, 17, 505, 492, 38],⟨areaIndex (2,8,9),true,(344/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[55, 5, 31, 502, 37, 487, 42],⟨areaIndex (3,7,9),true,(29289/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 484, 32, 35, 506, 491, 490],⟨areaIndex (3,4,8),true,(25461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, true⟩,[435, 31, 15, 3, 460, 507, 470],⟨areaIndex (1,4,7),false,(258423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[436, 32, 16, 4, 436],⟨areaIndex (2,3,7),false,(71271/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(71271/200000)⟩, ⟨areaIndex (1,4,7),false,(258423/1000000)⟩, ⟨areaIndex (3,4,8),true,(25461/250000)⟩,
   ⟨areaIndex (3,7,9),true,(29289/200000)⟩, ⟨areaIndex (2,8,9),true,(344/3125)⟩, ⟨areaIndex (2,3,7),true,(47787/250000)⟩,
   ⟨areaIndex (1,5,7),false,(276283/500000)⟩, ⟨areaIndex (2,7,9),true,(19893/200000)⟩, ⟨areaIndex (3,7,8),true,(26991/250000)⟩,
   ⟨areaIndex (4,7,8),true,(129231/1000000)⟩, ⟨areaIndex (2,5,7),false,(486097/1000000)⟩, ⟨areaIndex (2,4,7),true,(30587/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[437, 33, 17, 5, 437],⟨areaIndex (3,5,7),false,(383057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[438, 38, 496, 20, 503, 471],⟨areaIndex (2,4,8),false,(601863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[472, 15, 19, 13, 523, 16],⟨areaIndex (0,2,7),true,(331981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[473, 39, 498, 21, 48, 56],⟨areaIndex (1,5,8),true,(54037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[14, 491, 38, 499, 18, 28],⟨areaIndex (0,5,8),true,(37327/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[15, 492, 39, 500, 467, 477, 6],⟨areaIndex (1,4,8),false,(283091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[16, 493, 40, 501, 443, 6],⟨areaIndex (2,3,8),false,(157031/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[17, 494, 41, 502, 27, 40],⟨areaIndex (3,5,8),true,(36689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[18, 495, 42, 503, 60, 21],⟨areaIndex (4,5,8),true,(18463/100000)⟩⟩, .regular ⟨.polynomial 57,[17, 496],⟨areaIndex (1,3,5),true,(353907/500000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 497],⟨areaIndex (1,4,5),true,(729081/1000000)⟩⟩, .regular ⟨.polynomial 50,[20, 498],⟨areaIndex (2,4,5),true,(729081/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(729081/1000000)⟩, ⟨areaIndex (1,4,5),true,(729081/1000000)⟩, ⟨areaIndex (1,3,5),true,(353907/500000)⟩,
   ⟨areaIndex (4,5,8),true,(18463/100000)⟩, ⟨areaIndex (3,5,8),true,(36689/200000)⟩, ⟨areaIndex (2,3,8),false,(157031/250000)⟩,
   ⟨areaIndex (1,4,8),false,(283091/500000)⟩, ⟨areaIndex (0,5,8),true,(37327/250000)⟩, ⟨areaIndex (1,5,8),true,(54037/500000)⟩,
   ⟨areaIndex (0,2,7),true,(331981/1000000)⟩, ⟨areaIndex (2,4,8),false,(601863/1000000)⟩, ⟨areaIndex (3,5,7),false,(383057/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 33,[42, 7, 4],⟨areaIndex (0,3,5),true,(94853/200000)⟩⟩, .regular ⟨.polynomial 34,[8, 42, 500],⟨areaIndex (0,5,7),true,(35703/100000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 49, 501],⟨areaIndex (1,5,7),true,(328687/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 32, 48],⟨areaIndex (2,3,5),true,(741793/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[49, 19, 502],⟨areaIndex (3,5,9),true,(91459/200000)⟩⟩, .regular ⟨.polynomial 36,[25, 20, 502],⟨areaIndex (3,8,9),true,(347409/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[542, 2, 32, 60, 500],⟨areaIndex (1,2,5),true,(150979/1000000)⟩⟩, .regular ⟨.polynomial 4,[543, 516, 540, 529, 42],⟨areaIndex (0,2,9),true,(100861/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[34, 27, 0, 37, 32],⟨areaIndex (2,5,9),true,(137437/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 521, 531, 5, 36],⟨areaIndex (1,2,3),true,(72917/500000)⟩⟩,
   .regular ⟨.polynomial 62,[0, 5, 12, 522, 459],⟨areaIndex (1,3,9),true,(146103/1000000)⟩⟩, .regular ⟨.polynomial 52,[544, 25, 538, 525, 21],⟨areaIndex (0,3,4),true,(70343/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(70343/500000)⟩, ⟨areaIndex (1,3,9),true,(146103/1000000)⟩, ⟨areaIndex (1,2,3),true,(72917/500000)⟩,
   ⟨areaIndex (2,5,9),true,(137437/1000000)⟩, ⟨areaIndex (0,2,9),true,(100861/1000000)⟩, ⟨areaIndex (1,2,5),true,(150979/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(347409/1000000)⟩, ⟨areaIndex (3,5,9),true,(91459/200000)⟩, ⟨areaIndex (2,3,5),true,(741793/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(328687/1000000)⟩, ⟨areaIndex (0,5,7),true,(35703/100000)⟩, ⟨areaIndex (0,3,5),true,(94853/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 40,[38, 511, 10, 519, 34],⟨areaIndex (0,5,8),true,(149569/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 16, 14, 520, 495],⟨areaIndex (1,5,8),true,(27133/250000)⟩⟩,
   .regular ⟨.polynomial 66,[10, 513, 521, 59, 36],⟨areaIndex (3,5,8),true,(91799/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 514, 522, 40, 37],⟨areaIndex (4,5,8),true,(184641/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[56, 515, 13, 36, 27],⟨areaIndex (1,7,8),true,(128747/1000000)⟩⟩, .regular ⟨.polynomial 12,[46, 544, 516, 550, 524, 60, 507],⟨areaIndex (2,7,8),true,(73443/500000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 536, 16, 539, 547, 19, 513],⟨areaIndex (3,5,7),true,(8753/40000)⟩⟩, .regular ⟨.polynomial 16,[57, 48, 537, 45, 62, 12, 501],⟨areaIndex (0,1,7),true,(138207/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 49, 525, 46, 549, 20, 469],⟨areaIndex (0,4,7),true,(169929/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 528, 35, 47, 548, 17, 503],⟨areaIndex (0,3,8),true,(35541/250000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 529, 43, 48, 549, 51, 504],⟨areaIndex (0,7,8),true,(57649/500000)⟩⟩, .regular ⟨.polynomial 18,[544, 52, 528, 16, 541, 19, 505],⟨areaIndex (1,3,7),true,(149127/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(149127/1000000)⟩, ⟨areaIndex (0,7,8),true,(57649/500000)⟩, ⟨areaIndex (0,3,8),true,(35541/250000)⟩,
   ⟨areaIndex (0,4,7),true,(169929/1000000)⟩, ⟨areaIndex (0,1,7),true,(138207/500000)⟩, ⟨areaIndex (3,5,7),true,(8753/40000)⟩,
   ⟨areaIndex (2,7,8),true,(73443/500000)⟩, ⟨areaIndex (1,7,8),true,(128747/1000000)⟩, ⟨areaIndex (4,5,8),true,(184641/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(91799/500000)⟩, ⟨areaIndex (1,5,8),true,(27133/250000)⟩, ⟨areaIndex (0,5,8),true,(149569/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 54,[18, 47, 40, 529, 536, 45, 29],⟨areaIndex (4,7,9),true,(103101/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 4, 543],⟨areaIndex (0,1,4),true,(539343/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[553, 13, 10],⟨areaIndex (0,4,5),true,(42721/100000)⟩⟩, .regular ⟨.polynomial 47,[14, 4, 526],⟨areaIndex (0,5,7),true,(357867/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 11, 527],⟨areaIndex (1,5,7),true,(330279/1000000)⟩⟩, .regular ⟨.polynomial 55,[46, 58, 10],⟨areaIndex (2,3,5),true,(46423/62500)⟩⟩,
   .regular ⟨.polynomial 67,[47, 12, 50],⟨areaIndex (2,3,8),true,(222999/500000)⟩⟩, .regular ⟨.polynomial 23,[54, 13, 52],⟨areaIndex (2,4,8),true,(79693/200000)⟩⟩,
   .regular ⟨.polynomial 24,[539, 14, 531],⟨areaIndex (2,5,7),true,(166443/500000)⟩⟩, .regular ⟨.polynomial 26,[58, 8, 531],⟨areaIndex (4,5,9),true,(27007/62500)⟩⟩,
   .regular ⟨.polynomial 27,[0],⟨areaIndex (2,5,9),false,(35493/62500)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(42721/100000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(42721/100000)⟩, ⟨areaIndex (2,5,9),false,(35493/62500)⟩, ⟨areaIndex (4,5,9),true,(27007/62500)⟩,
   ⟨areaIndex (2,5,7),true,(166443/500000)⟩, ⟨areaIndex (2,4,8),true,(79693/200000)⟩, ⟨areaIndex (2,3,8),true,(222999/500000)⟩,
   ⟨areaIndex (2,3,5),true,(46423/62500)⟩, ⟨areaIndex (1,5,7),true,(330279/1000000)⟩, ⟨areaIndex (0,5,7),true,(357867/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(42721/100000)⟩, ⟨areaIndex (0,1,4),true,(539343/1000000)⟩, ⟨areaIndex (4,7,9),true,(103101/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[532, 12, 565, 16, 9, 37, 542],⟨areaIndex (4,5,7),true,(118339/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[532, 555, 16, 17, 570, 511],⟨areaIndex (2,4,7),true,(24489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[533, 556, 17, 18, 2, 31, 520],⟨areaIndex (2,5,7),false,(121189/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[533, 56, 568, 48, 566, 7, 53],⟨areaIndex (4,7,8),true,(129271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[530, 24, 27, 567, 569, 545, 21],⟨areaIndex (3,7,8),true,(108081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[526, 22, 12, 17, 563, 553, 32],⟨areaIndex (2,7,9),true,(24923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[526, 5, 13, 560, 526],⟨areaIndex (1,5,7),false,(551899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[527, 6, 14, 561, 33, 557, 13],⟨areaIndex (2,3,7),true,(38329/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[50, 4, 27, 562, 33, 547, 38],⟨areaIndex (3,7,9),true,(146913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 544, 28, 31, 566, 551, 550],⟨areaIndex (3,4,8),true,(20371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[495, 27, 13, 2, 495],⟨areaIndex (3,5,7),false,(382469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[496, 32, 554, 16, 561, 529],⟨areaIndex (2,4,8),false,(60059/100000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(60059/100000)⟩, ⟨areaIndex (3,5,7),false,(382469/1000000)⟩, ⟨areaIndex (3,4,8),true,(20371/200000)⟩,
   ⟨areaIndex (3,7,9),true,(146913/1000000)⟩, ⟨areaIndex (2,3,7),true,(38329/200000)⟩, ⟨areaIndex (1,5,7),false,(551899/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24923/250000)⟩, ⟨areaIndex (3,7,8),true,(108081/1000000)⟩, ⟨areaIndex (4,7,8),true,(129271/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(121189/250000)⟩, ⟨areaIndex (2,4,7),true,(24489/200000)⟩, ⟨areaIndex (4,5,7),true,(118339/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[530, 11, 15, 10, 581, 12],⟨areaIndex (0,2,7),true,(83111/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[531, 33, 556, 17, 42, 50],⟨areaIndex (1,5,8),true,(54267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[11, 549, 32, 557, 14, 22],⟨areaIndex (0,5,8),true,(18827/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 550, 33, 558, 21, 32],⟨areaIndex (3,5,8),true,(1153/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[13, 551, 34, 559, 52, 15],⟨areaIndex (4,5,8),true,(185279/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 552],⟨areaIndex (1,4,5),true,(729121/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 553],⟨areaIndex (2,4,5),true,(729121/1000000)⟩⟩, .regular ⟨.polynomial 68,[6, 584, 11],⟨areaIndex (0,2,3),true,(617089/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[34, 5, 4],⟨areaIndex (0,3,5),true,(23863/50000)⟩⟩, .regular ⟨.polynomial 34,[6, 34, 556],⟨areaIndex (0,5,7),true,(179457/500000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 41, 557],⟨areaIndex (1,5,7),true,(330281/1000000)⟩⟩, .regular ⟨.polynomial 59,[15, 26, 40],⟨areaIndex (2,3,5),true,(185839/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(185839/250000)⟩, ⟨areaIndex (1,5,7),true,(330281/1000000)⟩, ⟨areaIndex (0,5,7),true,(179457/500000)⟩,
   ⟨areaIndex (0,3,5),true,(23863/50000)⟩, ⟨areaIndex (0,2,3),true,(617089/1000000)⟩, ⟨areaIndex (2,4,5),true,(729121/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(729121/1000000)⟩, ⟨areaIndex (4,5,8),true,(185279/1000000)⟩, ⟨areaIndex (3,5,8),true,(1153/6250)⟩,
   ⟨areaIndex (0,5,8),true,(18827/125000)⟩, ⟨areaIndex (1,5,8),true,(54267/500000)⟩, ⟨areaIndex (0,2,7),true,(83111/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 65,[596, 0, 24, 50, 554],⟨areaIndex (1,2,5),true,(30419/200000)⟩⟩, .regular ⟨.polynomial 6,[0, 573, 583, 1, 26],⟨areaIndex (1,2,3),true,(146643/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[595, 16, 589, 576, 14],⟨areaIndex (0,3,4),true,(140997/1000000)⟩⟩, .regular ⟨.polynomial 40,[27, 562, 5, 570, 24],⟨areaIndex (0,5,8),true,(150817/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 11, 10, 571, 546],⟨areaIndex (1,5,8),true,(54441/500000)⟩⟩, .regular ⟨.polynomial 10,[10, 564, 572, 28, 26],⟨areaIndex (4,5,8),true,(185287/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[42, 565, 7, 25, 19],⟨areaIndex (1,7,8),true,(64797/500000)⟩⟩, .regular ⟨.polynomial 12,[34, 594, 566, 600, 574, 46, 557],⟨areaIndex (2,7,8),true,(146957/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 586, 10, 589, 597, 14, 563],⟨areaIndex (3,5,7),true,(13723/62500)⟩⟩, .regular ⟨.polynomial 16,[43, 36, 587, 33, 48, 8, 551],⟨areaIndex (0,1,7),true,(139021/500000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 37, 575, 34, 599, 15, 519],⟨areaIndex (0,4,7),true,(170313/1000000)⟩⟩, .regular ⟨.polynomial 46,[0, 578, 31, 35, 598, 38, 553],⟨areaIndex (0,7,8),true,(7233/62500)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(7233/62500)⟩, ⟨areaIndex (0,4,7),true,(170313/1000000)⟩, ⟨areaIndex (0,1,7),true,(139021/500000)⟩,
   ⟨areaIndex (3,5,7),true,(13723/62500)⟩, ⟨areaIndex (2,7,8),true,(146957/1000000)⟩, ⟨areaIndex (1,7,8),true,(64797/500000)⟩,
   ⟨areaIndex (4,5,8),true,(185287/1000000)⟩, ⟨areaIndex (1,5,8),true,(54441/500000)⟩, ⟨areaIndex (0,5,8),true,(150817/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(140997/1000000)⟩, ⟨areaIndex (1,2,3),true,(146643/1000000)⟩, ⟨areaIndex (1,2,5),true,(30419/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 18,[593, 39, 577, 11, 590, 12, 554],⟨areaIndex (1,3,7),true,(9339/62500)⟩⟩, .regular ⟨.polynomial 69,[17, 571, 16, 31, 37, 28, 522],⟨areaIndex (0,7,9),true,(184929/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 3, 592],⟨areaIndex (0,1,4),true,(108271/200000)⟩⟩, .regular ⟨.polynomial 70,[604, 1, 30],⟨areaIndex (0,3,9),true,(212421/500000)⟩⟩,
   .regular ⟨.polynomial 22,[603, 12, 10],⟨areaIndex (0,4,5),true,(26819/62500)⟩⟩, .regular ⟨.polynomial 47,[13, 5, 576],⟨areaIndex (0,5,7),true,(71909/200000)⟩⟩,
   .regular ⟨.polynomial 48,[596, 11, 38],⟨areaIndex (1,4,8),true,(70373/200000)⟩⟩, .regular ⟨.polynomial 49,[14, 12, 578],⟨areaIndex (1,5,7),true,(82869/250000)⟩⟩,
   .regular ⟨.polynomial 55,[36, 47, 11],⟨areaIndex (2,3,5),true,(744099/1000000)⟩⟩, .regular ⟨.polynomial 24,[588, 13, 580],⟨areaIndex (2,5,7),true,(332957/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 37, 580],⟨areaIndex (3,5,9),true,(459481/1000000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(26819/62500)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(26819/62500)⟩, ⟨areaIndex (3,5,9),true,(459481/1000000)⟩, ⟨areaIndex (2,5,7),true,(332957/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(744099/1000000)⟩, ⟨areaIndex (1,5,7),true,(82869/250000)⟩, ⟨areaIndex (1,4,8),true,(70373/200000)⟩,
   ⟨areaIndex (0,5,7),true,(71909/200000)⟩, ⟨areaIndex (0,4,5),true,(26819/62500)⟩, ⟨areaIndex (0,3,9),true,(212421/500000)⟩,
   ⟨areaIndex (0,1,4),true,(108271/200000)⟩, ⟨areaIndex (0,7,9),true,(184929/1000000)⟩, ⟨areaIndex (1,3,7),true,(9339/62500)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 29,[3],⟨areaIndex (3,4,5),false,(255901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[581, 12, 614, 15, 8, 31, 591],⟨areaIndex (4,5,7),true,(237187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[581, 604, 15, 16, 2, 25, 568],⟨areaIndex (2,5,7),false,(241869/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[571, 1, 7, 605, 25, 601, 6],⟨areaIndex (2,3,7),true,(192019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[537, 19, 6, 0, 602, 570],⟨areaIndex (2,4,7),false,(301067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 588, 21, 596, 5, 11],⟨areaIndex (0,5,8),true,(7581/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 589, 22, 597, 35, 4],⟨areaIndex (4,5,8),true,(7431/40000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(7431/40000)⟩, ⟨areaIndex (0,5,8),true,(7581/50000)⟩, ⟨areaIndex (2,4,7),false,(301067/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(192019/1000000)⟩, ⟨areaIndex (2,5,7),false,(241869/500000)⟩, ⟨areaIndex (4,5,7),true,(237187/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(255901/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(108271/200000)⟩, ⟨areaIndex (0,2,3),true,(617089/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(26819/62500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(212421/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(71909/200000)⟩,
   ⟨areaIndex (0,5,8),true,(7581/50000)⟩, ⟨areaIndex (0,7,8),true,(7233/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(729121/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(70373/200000)⟩,
   ⟨areaIndex (2,3,5),true,(744099/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(301067/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(332957/1000000)⟩, ⟨areaIndex (3,4,5),false,(255901/1000000)⟩, ⟨areaIndex (3,5,9),true,(459481/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(7431/40000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppppmStage0
