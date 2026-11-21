module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(125739/500000)), ((21139/200000),(434349/1000000)), ((552923/1000000),(881577/1000000)), ((48287/100000),(907/1000)), ((50199/250000),(490561/1000000)), ((417957/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((68889/200000),(328227/500000)), ((168949/500000),(295561/500000)), ((27513/62500),(47677/62500)), ((586423/1000000),(212207/250000)), ((405547/500000),(1)), ((119863/1000000),(698983/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) true, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(19436551031/40000000000)⟩, ⟨areaIndex (2,4,9),false,(693207786841/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(125210610311/250000000000)⟩,
   ⟨areaIndex (2,3,4),false,(766456189/1000000000)⟩, ⟨areaIndex (1,3,8),false,(59758483223/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(84838358013/100000000000)⟩, ⟨areaIndex (1,2,9),false,(271164164003/500000000000)⟩, ⟨areaIndex (1,2,8),false,(82323795787/125000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(201811661607/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(259609863753/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(92595628657/500000000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(4019896917/15625000000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(13440394537/100000000000)⟩,
   ⟨areaIndex (0,2,4),true,(232185403147/500000000000)⟩, ⟨areaIndex (0,2,3),true,(320577919461/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(48610080061/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(6379856919/62500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(117094091163/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(31646204973/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (19436551031/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (693207786841/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (125210610311/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (766456189/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (59758483223/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (84838358013/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (271164164003/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (82323795787/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (201811661607/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (259609863753/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (92595628657/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (4019896917/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (13440394537/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (232185403147/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (320577919461/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (48610080061/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (6379856919/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (117094091163/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (31646204973/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 2 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 1 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 2 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 8 0 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 8 2 4 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 0 3 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 1 3 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 7 0 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 1 3 4

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 1 3 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,4,5,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,3,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,4,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 3 1 4 7 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 7 2 3 5 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 8 0 2 3 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 4 1 7 8 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,2,4,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (4,7,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,2,4) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 4 1 3 5 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,7,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,3,4,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 3 5 0 4 7 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 3 5 1 4 7 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,3,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,3,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,4,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 41, 18],⟨areaIndex (0,3,8),false,(66233/125000)⟩⟩, .regular ⟨.polynomial 0,[12, 44, 19],⟨areaIndex (0,5,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[40, 32, 38, 35, 6],⟨areaIndex (1,4,7),true,(61239/500000)⟩⟩, .regular ⟨.polynomial 2,[57, 23, 47, 41, 15],⟨areaIndex (1,3,7),true,(1683/12500)⟩⟩,
   .regular ⟨.polynomial 3,[53, 23, 50, 32, 7],⟨areaIndex (0,3,9),true,(61553/500000)⟩⟩, .regular ⟨.polynomial 4,[51, 23, 48, 26, 16],⟨areaIndex (3,4,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 5,[59, 26, 52, 3, 12],⟨areaIndex (0,4,7),true,(138697/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 21, 49, 23, 7],⟨areaIndex (0,4,8),true,(159371/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 22, 40, 24, 8],⟨areaIndex (1,4,8),true,(156267/1000000)⟩⟩, .regular ⟨.polynomial 8,[48, 28, 41, 37, 10],⟨areaIndex (1,3,9),true,(105583/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[32, 64, 40, 59, 50, 54, 9],⟨areaIndex (1,2,7),true,(8313/62500)⟩⟩, .regular ⟨.polynomial 10,[27, 65, 41, 57, 2, 55, 10],⟨areaIndex (1,4,7),true,(11063/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(11063/62500)⟩, ⟨areaIndex (1,2,7),true,(8313/62500)⟩, ⟨areaIndex (1,3,9),true,(105583/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(156267/1000000)⟩, ⟨areaIndex (0,4,8),true,(159371/1000000)⟩, ⟨areaIndex (0,4,7),true,(138697/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25703/250000)⟩, ⟨areaIndex (0,3,9),true,(61553/500000)⟩, ⟨areaIndex (1,3,7),true,(1683/12500)⟩,
   ⟨areaIndex (1,4,7),true,(61239/500000)⟩, ⟨areaIndex (0,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,3,8),false,(66233/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[37, 7, 26, 61, 36, 55, 24],⟨areaIndex (2,8,9),true,(147543/1000000)⟩⟩, .regular ⟨.polynomial 12,[59, 43, 33, 64, 57, 4, 17],⟨areaIndex (0,4,7),true,(179981/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[41, 44, 37, 5, 40, 45, 22],⟨areaIndex (4,5,7),true,(24531/250000)⟩⟩, .regular ⟨.polynomial 14,[60, 40, 33, 63, 58, 42, 13],⟨areaIndex (2,3,4),true,(73039/200000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 41, 46, 0, 51, 42, 25],⟨areaIndex (3,7,8),true,(93353/1000000)⟩⟩, .regular ⟨.polynomial 16,[62, 39, 35, 64, 60, 40, 15],⟨areaIndex (2,3,7),true,(101339/500000)⟩⟩,
   .regular ⟨.polynomial 17,[72, 34, 64, 48, 71, 1, 24],⟨areaIndex (0,7,8),true,(53153/500000)⟩⟩, .regular ⟨.polynomial 18,[40, 49, 53, 2, 56, 35, 25],⟨areaIndex (5,7,8),true,(13331/125000)⟩⟩,
   .regular ⟨.polynomial 19,[64, 1, 3],⟨areaIndex (0,3,8),true,(292659/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 51, 43],⟨areaIndex (1,2,8),true,(9969/31250)⟩⟩,
   .regular ⟨.polynomial 21,[28, 13, 16],⟨areaIndex (1,3,8),false,(117861/200000)⟩⟩, .regular ⟨.polynomial 22,[19, 53, 6],⟨areaIndex (1,3,8),true,(320993/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(320993/1000000)⟩, ⟨areaIndex (1,3,8),false,(117861/200000)⟩, ⟨areaIndex (1,2,8),true,(9969/31250)⟩,
   ⟨areaIndex (0,3,8),true,(292659/1000000)⟩, ⟨areaIndex (5,7,8),true,(13331/125000)⟩, ⟨areaIndex (0,7,8),true,(53153/500000)⟩,
   ⟨areaIndex (2,3,7),true,(101339/500000)⟩, ⟨areaIndex (3,7,8),true,(93353/1000000)⟩, ⟨areaIndex (2,3,4),true,(73039/200000)⟩,
   ⟨areaIndex (4,5,7),true,(24531/250000)⟩, ⟨areaIndex (0,4,7),true,(179981/1000000)⟩, ⟨areaIndex (2,8,9),true,(147543/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[50, 47, 9],⟨areaIndex (2,4,5),true,(71031/250000)⟩⟩, .regular ⟨.polynomial 24,[50, 12, 39],⟨areaIndex (2,4,9),true,(333543/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[49, 48, 6],⟨areaIndex (2,5,8),true,(36581/125000)⟩⟩, .regular ⟨.polynomial 26,[21, 10, 43],⟨areaIndex (3,4,7),true,(57833/200000)⟩⟩,
   .regular ⟨.polynomial 27,[46, 11, 8],⟨areaIndex (3,5,7),true,(293001/1000000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 6] ⟨areaIndex (1,2,3),true,(135241/1000000)⟩,
   .regular ⟨.polynomial 29,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (2,3,4),false,(178969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[44, 4, 18, 76, 86, 70],⟨areaIndex (1,3,7),true,(136633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[45, 5, 19, 77, 83, 23, 65],⟨areaIndex (1,7,9),true,(167837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[45, 52, 75, 13, 45],⟨areaIndex (0,5,8),false,(247239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[46, 53, 76, 14, 84, 64],⟨areaIndex (2,3,8),true,(264639/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(264639/1000000)⟩, ⟨areaIndex (0,5,8),false,(247239/500000)⟩, ⟨areaIndex (1,7,9),true,(167837/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(136633/1000000)⟩, ⟨areaIndex (2,3,4),false,(178969/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,3),true,(135241/1000000)⟩, ⟨areaIndex (3,5,7),true,(293001/1000000)⟩, ⟨areaIndex (3,4,7),true,(57833/200000)⟩,
   ⟨areaIndex (2,5,8),true,(36581/125000)⟩, ⟨areaIndex (2,4,9),true,(333543/1000000)⟩, ⟨areaIndex (2,4,5),true,(71031/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[47, 54, 77, 15, 82, 57],⟨areaIndex (3,4,8),true,(20851/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[36, 20, 18, 81, 92, 7, 15],⟨areaIndex (1,2,7),true,(70571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[46, 60, 68, 0, 72, 13, 55],⟨areaIndex (4,5,7),true,(133007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[45, 2, 30, 15, 45],⟨areaIndex (1,3,8),false,(293931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[46, 3, 31, 16, 79, 68, 14],⟨areaIndex (2,8,9),true,(184011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[1, 24, 71, 8, 94, 87, 33],⟨areaIndex (0,4,7),true,(109093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 13, 65, 24, 97, 96, 94],⟨areaIndex (0,1,7),true,(12461/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 61, 16, 7, 98, 97, 95],⟨areaIndex (0,1,8),true,(114047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[13, 62, 17, 8, 93, 55],⟨areaIndex (0,3,8),false,(473041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[14, 63, 18, 9, 15, 50],⟨areaIndex (1,3,8),false,(555293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[47, 60, 5, 71, 55, 53],⟨areaIndex (1,2,8),false,(320229/500000)⟩⟩, .regular ⟨.polynomial 31,[28, 63],⟨areaIndex (0,3,4),true,(176539/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(176539/250000)⟩, ⟨areaIndex (1,2,8),false,(320229/500000)⟩, ⟨areaIndex (1,3,8),false,(555293/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(473041/1000000)⟩, ⟨areaIndex (0,1,8),true,(114047/1000000)⟩, ⟨areaIndex (0,1,7),true,(12461/125000)⟩,
   ⟨areaIndex (0,4,7),true,(109093/500000)⟩, ⟨areaIndex (2,8,9),true,(184011/1000000)⟩, ⟨areaIndex (1,3,8),false,(293931/500000)⟩,
   ⟨areaIndex (4,5,7),true,(133007/1000000)⟩, ⟨areaIndex (1,2,7),true,(70571/500000)⟩, ⟨areaIndex (3,4,8),true,(20851/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[29, 28],⟨areaIndex (0,3,5),true,(179951/250000)⟩⟩, .regular ⟨.polynomial 33,[79, 29],⟨areaIndex (1,3,5),true,(353249/500000)⟩⟩,
   .regular ⟨.polynomial 34,[62, 94, 8],⟨areaIndex (3,4,7),false,(496061/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 81, 73],⟨areaIndex (1,2,8),true,(163571/500000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 82, 35],⟨areaIndex (1,3,8),true,(161493/500000)⟩⟩, .regular ⟨.polynomial 37,[83, 19, 66],⟨areaIndex (1,8,9),true,(353837/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 79, 17],⟨areaIndex (2,3,4),true,(230947/500000)⟩⟩, .regular ⟨.polynomial 39,[81, 78, 16],⟨areaIndex (2,4,5),true,(319007/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[81, 15, 70],⟨areaIndex (2,4,9),true,(370011/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 40, 73],⟨areaIndex (3,4,7),true,(18163/62500)⟩⟩,
   .regular ⟨.polynomial 2,[112, 0, 102, 96, 70],⟨areaIndex (1,3,7),true,(34229/250000)⟩⟩, .regular ⟨.polynomial 3,[108, 78, 11, 87, 27],⟨areaIndex (0,3,9),true,(133383/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(133383/1000000)⟩, ⟨areaIndex (1,3,7),true,(34229/250000)⟩, ⟨areaIndex (3,4,7),true,(18163/62500)⟩,
   ⟨areaIndex (2,4,9),true,(370011/1000000)⟩, ⟨areaIndex (2,4,5),true,(319007/1000000)⟩, ⟨areaIndex (2,3,4),true,(230947/500000)⟩,
   ⟨areaIndex (1,8,9),true,(353837/1000000)⟩, ⟨areaIndex (1,3,8),true,(161493/500000)⟩, ⟨areaIndex (1,2,8),true,(163571/500000)⟩,
   ⟨areaIndex (3,4,7),false,(496061/1000000)⟩, ⟨areaIndex (1,3,5),true,(353249/500000)⟩, ⟨areaIndex (0,3,5),true,(179951/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[12, 78, 39, 81, 71],⟨areaIndex (3,4,8),true,(5277/50000)⟩⟩, .regular ⟨.polynomial 42,[31, 80, 99, 89, 29],⟨areaIndex (1,3,9),true,(107727/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 78, 20, 1, 11],⟨areaIndex (0,4,8),true,(22351/125000)⟩⟩, .regular ⟨.polynomial 44,[101, 79, 51, 2, 12],⟨areaIndex (1,4,8),true,(20971/125000)⟩⟩,
   .regular ⟨.polynomial 9,[86, 118, 94, 113, 12, 108, 19],⟨areaIndex (1,2,7),true,(3169/20000)⟩⟩, .regular ⟨.polynomial 10,[81, 119, 95, 17, 1, 109, 20],⟨areaIndex (1,4,7),true,(202921/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 6, 81, 120, 98, 110, 78],⟨areaIndex (1,7,9),true,(168169/1000000)⟩⟩, .regular ⟨.polynomial 46,[96, 97, 85, 2, 40, 8, 69],⟨areaIndex (1,5,7),true,(23829/100000)⟩⟩,
   .regular ⟨.polynomial 47,[117, 98, 50, 24, 112, 16, 22],⟨areaIndex (0,2,7),true,(30021/200000)⟩⟩, .regular ⟨.polynomial 14,[20, 94, 87, 117, 48, 13, 37],⟨areaIndex (0,5,8),true,(284251/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 95, 100, 15, 17, 96, 79],⟨areaIndex (3,7,8),true,(110489/1000000)⟩⟩, .regular ⟨.polynomial 48,[101, 14, 17, 97, 4, 96, 80],⟨areaIndex (7,8,9),true,(2673/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(2673/25000)⟩, ⟨areaIndex (3,7,8),true,(110489/1000000)⟩, ⟨areaIndex (0,5,8),true,(284251/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(30021/200000)⟩, ⟨areaIndex (1,5,7),true,(23829/100000)⟩, ⟨areaIndex (1,7,9),true,(168169/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(202921/1000000)⟩, ⟨areaIndex (1,2,7),true,(3169/20000)⟩, ⟨areaIndex (1,4,8),true,(20971/125000)⟩,
   ⟨areaIndex (0,4,8),true,(22351/125000)⟩, ⟨areaIndex (1,3,9),true,(107727/1000000)⟩, ⟨areaIndex (3,4,8),true,(5277/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[23, 94, 90, 3, 51, 95, 37],⟨areaIndex (2,3,7),true,(54663/250000)⟩⟩, .regular ⟨.polynomial 17,[127, 89, 25, 103, 126, 2, 79],⟨areaIndex (0,7,8),true,(27501/250000)⟩⟩,
   .regular ⟨.polynomial 18,[95, 104, 108, 3, 24, 90, 80],⟨areaIndex (5,7,8),true,(111759/1000000)⟩⟩, .regular ⟨.polynomial 19,[119, 1, 4],⟨areaIndex (0,3,8),true,(313493/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 10, 102],⟨areaIndex (1,2,4),true,(454371/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 107, 99],⟨areaIndex (1,2,8),true,(6889/20000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 108, 7],⟨areaIndex (1,3,8),true,(68081/200000)⟩⟩, .regular ⟨.polynomial 25,[102, 101, 4],⟨areaIndex (2,5,8),true,(297759/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 9, 96],⟨areaIndex (3,4,7),true,(309029/1000000)⟩⟩, .regular ⟨.polynomial 50,[97, 95, 9],⟨areaIndex (4,7,9),true,(7323/25000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 36] ⟨areaIndex (1,2,3),true,(157479/1000000)⟩, .regular ⟨.polynomial 30,[27],⟨areaIndex (2,3,4),false,(680993/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(680993/1000000)⟩, ⟨areaIndex (1,2,3),true,(157479/1000000)⟩, ⟨areaIndex (4,7,9),true,(7323/25000)⟩,
   ⟨areaIndex (3,4,7),true,(309029/1000000)⟩, ⟨areaIndex (2,5,8),true,(297759/1000000)⟩, ⟨areaIndex (1,3,8),true,(68081/200000)⟩,
   ⟨areaIndex (1,2,8),true,(6889/20000)⟩, ⟨areaIndex (1,2,4),true,(454371/1000000)⟩, ⟨areaIndex (0,3,8),true,(313493/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(111759/1000000)⟩, ⟨areaIndex (0,7,8),true,(27501/250000)⟩, ⟨areaIndex (2,3,7),true,(54663/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[96, 3, 42, 128, 138, 122],⟨areaIndex (1,3,7),true,(140527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[97, 4, 43, 129, 135, 23, 117],⟨areaIndex (1,7,9),true,(42203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[97, 104, 16, 10, 97],⟨areaIndex (0,5,8),false,(118411/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[98, 105, 17, 11, 140, 93, 121],⟨areaIndex (1,4,8),false,(378221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[99, 106, 18, 12, 137, 117],⟨areaIndex (2,3,8),true,(281067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[100, 107, 19, 13, 41, 110],⟨areaIndex (3,4,8),true,(107741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 112, 120, 25, 124, 34, 107],⟨areaIndex (4,5,7),true,(27841/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[45, 20, 121, 6, 144, 43, 28],⟨areaIndex (0,4,7),true,(231367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[61, 110, 12, 3, 141, 103],⟨areaIndex (0,3,8),false,(468081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[62, 111, 13, 4, 10, 98],⟨areaIndex (1,3,8),false,(547433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[43, 110, 23, 4, 148, 147, 51],⟨areaIndex (0,1,8),true,(5727/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[44, 111, 24, 5, 45, 129, 27],⟨areaIndex (1,5,8),true,(36807/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(36807/125000)⟩, ⟨areaIndex (0,1,8),true,(5727/50000)⟩, ⟨areaIndex (1,3,8),false,(547433/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(468081/1000000)⟩, ⟨areaIndex (0,4,7),true,(231367/1000000)⟩, ⟨areaIndex (4,5,7),true,(27841/200000)⟩,
   ⟨areaIndex (3,4,8),true,(107741/1000000)⟩, ⟨areaIndex (2,3,8),true,(281067/1000000)⟩, ⟨areaIndex (1,4,8),false,(378221/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(118411/250000)⟩, ⟨areaIndex (1,7,9),true,(42203/250000)⟩, ⟨areaIndex (1,3,7),true,(140527/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[22, 112],⟨areaIndex (0,3,4),true,(354927/500000)⟩⟩, .regular ⟨.polynomial 32,[23, 22],⟨areaIndex (0,3,5),true,(728613/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[120, 27],⟨areaIndex (2,3,5),true,(710339/1000000)⟩⟩, .regular ⟨.polynomial 52,[30, 7, 125],⟨areaIndex (0,2,4),true,(59309/125000)⟩⟩,
   .regular ⟨.polynomial 34,[112, 144, 8],⟨areaIndex (3,4,7),false,(1509/3125)⟩⟩, .regular ⟨.polynomial 53,[22, 5, 119],⟨areaIndex (1,3,5),true,(727861/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 132, 31],⟨areaIndex (1,3,8),true,(21501/62500)⟩⟩, .regular ⟨.polynomial 37,[133, 17, 31],⟨areaIndex (1,8,9),true,(92183/250000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 129, 14],⟨areaIndex (2,3,4),true,(30113/62500)⟩⟩, .regular ⟨.polynomial 39,[131, 128, 14],⟨areaIndex (2,4,5),true,(65041/200000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 35, 122],⟨areaIndex (3,4,7),true,(31123/100000)⟩⟩, .regular ⟨.polynomial 2,[161, 0, 151, 145, 119],⟨areaIndex (1,3,7),true,(70479/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(70479/500000)⟩, ⟨areaIndex (3,4,7),true,(31123/100000)⟩, ⟨areaIndex (2,4,5),true,(65041/200000)⟩,
   ⟨areaIndex (2,3,4),true,(30113/62500)⟩, ⟨areaIndex (1,8,9),true,(92183/250000)⟩, ⟨areaIndex (1,3,8),true,(21501/62500)⟩,
   ⟨areaIndex (1,3,5),true,(727861/1000000)⟩, ⟨areaIndex (3,4,7),false,(1509/3125)⟩, ⟨areaIndex (0,2,4),true,(59309/125000)⟩,
   ⟨areaIndex (2,3,5),true,(710339/1000000)⟩, ⟨areaIndex (0,3,5),true,(728613/1000000)⟩, ⟨areaIndex (0,3,4),true,(354927/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 3,[157, 127, 11, 136, 24],⟨areaIndex (0,3,9),true,(140721/1000000)⟩⟩, .regular ⟨.polynomial 54,[158, 127, 33, 10, 120],⟨areaIndex (2,3,8),true,(286887/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 128, 34, 131, 121],⟨areaIndex (3,4,8),true,(27033/250000)⟩⟩, .regular ⟨.polynomial 43,[14, 127, 19, 0, 10],⟨areaIndex (0,4,8),true,(47131/250000)⟩⟩,
   .regular ⟨.polynomial 44,[150, 128, 46, 1, 11],⟨areaIndex (1,4,8),true,(1791/10000)⟩⟩, .regular ⟨.polynomial 55,[143, 127, 9, 129, 25],⟨areaIndex (7,8,9),true,(56767/500000)⟩⟩,
   .regular ⟨.polynomial 9,[136, 168, 144, 163, 36, 158, 21],⟨areaIndex (1,2,7),true,(10223/62500)⟩⟩, .regular ⟨.polynomial 10,[131, 169, 145, 18, 2, 159, 22],⟨areaIndex (1,4,7),true,(104029/500000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 7, 34, 170, 148, 160, 128],⟨areaIndex (1,7,9),true,(86819/500000)⟩⟩, .regular ⟨.polynomial 47,[166, 147, 44, 22, 161, 39, 23],⟨areaIndex (0,2,7),true,(79363/500000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 143, 136, 18, 42, 12, 34],⟨areaIndex (0,5,8),true,(157003/500000)⟩⟩, .regular ⟨.polynomial 56,[17, 144, 137, 42, 16, 13, 35],⟨areaIndex (1,5,8),true,(65147/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(65147/200000)⟩, ⟨areaIndex (0,5,8),true,(157003/500000)⟩, ⟨areaIndex (0,2,7),true,(79363/500000)⟩,
   ⟨areaIndex (1,7,9),true,(86819/500000)⟩, ⟨areaIndex (1,4,7),true,(104029/500000)⟩, ⟨areaIndex (1,2,7),true,(10223/62500)⟩,
   ⟨areaIndex (7,8,9),true,(56767/500000)⟩, ⟨areaIndex (1,4,8),true,(1791/10000)⟩, ⟨areaIndex (0,4,8),true,(47131/250000)⟩,
   ⟨areaIndex (3,4,8),true,(27033/250000)⟩, ⟨areaIndex (2,3,8),true,(286887/1000000)⟩, ⟨areaIndex (0,3,9),true,(140721/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[12, 145, 150, 15, 17, 146, 129],⟨areaIndex (3,7,8),true,(115881/1000000)⟩⟩, .regular ⟨.polynomial 16,[23, 143, 139, 3, 45, 144, 34],⟨areaIndex (2,3,7),true,(235783/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[176, 138, 25, 152, 175, 1, 128],⟨areaIndex (0,7,8),true,(111153/1000000)⟩⟩, .regular ⟨.polynomial 18,[144, 153, 157, 2, 21, 139, 129],⟨areaIndex (5,7,8),true,(57639/500000)⟩⟩,
   .regular ⟨.polynomial 19,[168, 1, 3],⟨areaIndex (0,3,8),true,(160017/500000)⟩⟩, .regular ⟨.polynomial 49,[10, 9, 151],⟨areaIndex (1,2,4),true,(232313/500000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 156, 148],⟨areaIndex (1,2,8),true,(5462/15625)⟩⟩, .regular ⟨.polynomial 22,[19, 157, 6],⟨areaIndex (1,3,8),true,(349839/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[158, 11, 14],⟨areaIndex (1,8,9),true,(95043/250000)⟩⟩, .regular ⟨.polynomial 58,[19, 154, 18],⟨areaIndex (2,3,4),true,(488019/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[153, 152, 6],⟨areaIndex (2,5,8),true,(150639/500000)⟩⟩, .regular ⟨.polynomial 26,[20, 10, 147],⟨areaIndex (3,4,7),true,(317013/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(317013/1000000)⟩, ⟨areaIndex (2,5,8),true,(150639/500000)⟩, ⟨areaIndex (2,3,4),true,(488019/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(95043/250000)⟩, ⟨areaIndex (1,3,8),true,(349839/1000000)⟩, ⟨areaIndex (1,2,8),true,(5462/15625)⟩,
   ⟨areaIndex (1,2,4),true,(232313/500000)⟩, ⟨areaIndex (0,3,8),true,(160017/500000)⟩, ⟨areaIndex (5,7,8),true,(57639/500000)⟩,
   ⟨areaIndex (0,7,8),true,(111153/1000000)⟩, ⟨areaIndex (2,3,7),true,(235783/1000000)⟩, ⟨areaIndex (3,7,8),true,(115881/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 50,[148, 146, 18],⟨areaIndex (4,7,9),true,(149767/500000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 39] ⟨areaIndex (1,2,3),true,(32501/200000)⟩,
   .regular ⟨.polynomial 29,[35],⟨areaIndex (3,4,5),false,(289661/1000000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (2,4,5),false,(511981/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[30],⟨areaIndex (2,3,4),false,(134959/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[149, 5, 45, 181, 191, 175],⟨areaIndex (1,3,7),true,(35523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[150, 6, 46, 182, 149, 159],⟨areaIndex (3,5,7),false,(64471/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[150, 157, 20, 14, 150],⟨areaIndex (0,5,8),false,(467103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[151, 158, 21, 15, 193, 146, 174],⟨areaIndex (1,4,8),false,(18527/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[152, 159, 22, 16, 190, 42],⟨areaIndex (2,3,8),true,(146083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[153, 160, 23, 17, 45, 163],⟨areaIndex (3,4,8),true,(108823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[96, 165, 173, 28, 177, 37, 160],⟨areaIndex (4,5,7),true,(28021/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(28021/200000)⟩, ⟨areaIndex (3,4,8),true,(108823/1000000)⟩, ⟨areaIndex (2,3,8),true,(146083/500000)⟩,
   ⟨areaIndex (1,4,8),false,(18527/50000)⟩, ⟨areaIndex (0,5,8),false,(467103/1000000)⟩, ⟨areaIndex (3,5,7),false,(64471/125000)⟩,
   ⟨areaIndex (1,3,7),true,(35523/250000)⟩, ⟨areaIndex (2,3,4),false,(134959/200000)⟩, ⟨areaIndex (2,4,5),false,(511981/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(289661/1000000)⟩, ⟨areaIndex (1,2,3),true,(32501/200000)⟩, ⟨areaIndex (4,7,9),true,(149767/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[50, 23, 174, 6, 197, 47, 32],⟨areaIndex (0,4,7),true,(118167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 2, 170, 3, 155, 154],⟨areaIndex (1,2,8),false,(39967/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[115, 164, 15, 4, 195, 157],⟨areaIndex (0,3,8),false,(232333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[116, 165, 16, 5, 13, 152],⟨areaIndex (1,3,8),false,(135769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 4, 171, 174, 11, 13],⟨areaIndex (3,4,7),false,(241131/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[0, 165, 28, 6, 203, 202, 106],⟨areaIndex (0,1,8),true,(115159/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 166],⟨areaIndex (0,3,4),true,(711003/1000000)⟩⟩, .regular ⟨.polynomial 32,[28, 27],⟨areaIndex (0,3,5),true,(733281/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[174, 31],⟨areaIndex (2,3,5),true,(715731/1000000)⟩⟩, .regular ⟨.polynomial 52,[35, 8, 179],⟨areaIndex (0,2,4),true,(24403/50000)⟩⟩,
   .regular ⟨.polynomial 34,[166, 198, 9],⟨areaIndex (3,4,7),false,(477913/1000000)⟩⟩, .regular ⟨.polynomial 53,[27, 35, 173],⟨areaIndex (1,3,5),true,(384287/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(384287/500000)⟩, ⟨areaIndex (3,4,7),false,(477913/1000000)⟩, ⟨areaIndex (0,2,4),true,(24403/50000)⟩,
   ⟨areaIndex (2,3,5),true,(715731/1000000)⟩, ⟨areaIndex (0,3,5),true,(733281/1000000)⟩, ⟨areaIndex (0,3,4),true,(711003/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(115159/1000000)⟩, ⟨areaIndex (3,4,7),false,(241131/500000)⟩, ⟨areaIndex (1,3,8),false,(135769/250000)⟩,
   ⟨areaIndex (0,3,8),false,(232333/500000)⟩, ⟨areaIndex (1,2,8),false,(39967/62500)⟩, ⟨areaIndex (0,4,7),true,(118167/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[18, 186, 35],⟨areaIndex (1,3,8),true,(350973/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 182, 14],⟨areaIndex (2,3,4),true,(493989/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[184, 181, 14],⟨areaIndex (2,4,5),true,(65221/200000)⟩⟩, .regular ⟨.polynomial 41,[16, 38, 175],⟨areaIndex (3,4,7),true,(39713/125000)⟩⟩,
   .regular ⟨.polynomial 2,[214, 0, 204, 198, 172],⟨areaIndex (1,3,7),true,(142227/1000000)⟩⟩, .regular ⟨.polynomial 3,[210, 180, 10, 189, 24],⟨areaIndex (0,3,9),true,(35543/250000)⟩⟩,
   .regular ⟨.polynomial 54,[211, 180, 37, 9, 173],⟨areaIndex (2,3,8),true,(147063/500000)⟩⟩, .regular ⟨.polynomial 4,[12, 181, 38, 184, 174],⟨areaIndex (3,4,8),true,(6809/62500)⟩⟩,
   .regular ⟨.polynomial 44,[202, 180, 48, 0, 9],⟨areaIndex (1,4,8),true,(91239/500000)⟩⟩, .regular ⟨.polynomial 55,[195, 179, 36, 181, 24],⟨areaIndex (7,8,9),true,(118759/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[188, 220, 196, 215, 39, 210, 19],⟨areaIndex (1,2,7),true,(82897/500000)⟩⟩, .regular ⟨.polynomial 10,[183, 221, 197, 16, 2, 211, 20],⟨areaIndex (1,4,7),true,(210493/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(210493/1000000)⟩, ⟨areaIndex (1,2,7),true,(82897/500000)⟩, ⟨areaIndex (7,8,9),true,(118759/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(91239/500000)⟩, ⟨areaIndex (3,4,8),true,(6809/62500)⟩, ⟨areaIndex (2,3,8),true,(147063/500000)⟩,
   ⟨areaIndex (0,3,9),true,(35543/250000)⟩, ⟨areaIndex (1,3,7),true,(142227/1000000)⟩, ⟨areaIndex (3,4,7),true,(39713/125000)⟩,
   ⟨areaIndex (2,4,5),true,(65221/200000)⟩, ⟨areaIndex (2,3,4),true,(493989/1000000)⟩, ⟨areaIndex (1,3,8),true,(350973/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[0, 6, 35, 222, 200, 212, 180],⟨areaIndex (1,7,9),true,(175737/1000000)⟩⟩, .regular ⟨.polynomial 47,[218, 199, 47, 19, 213, 42, 21],⟨areaIndex (0,2,7),true,(164757/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 195, 188, 16, 45, 11, 33],⟨areaIndex (0,5,8),true,(161493/500000)⟩⟩, .regular ⟨.polynomial 56,[15, 196, 189, 45, 14, 12, 34],⟨areaIndex (1,5,8),true,(84893/250000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 197, 202, 14, 15, 198, 181],⟨areaIndex (3,7,8),true,(14791/125000)⟩⟩, .regular ⟨.polynomial 16,[21, 195, 191, 3, 48, 196, 33],⟨areaIndex (2,3,7),true,(242517/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[29, 192, 190, 22, 51, 195, 35],⟨areaIndex (0,4,8),true,(194877/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 193, 191, 19, 205, 196, 36],⟨areaIndex (1,4,8),true,(48327/250000)⟩⟩,
   .regular ⟨.polynomial 17,[230, 192, 25, 206, 229, 3, 182],⟨areaIndex (0,7,8),true,(111617/1000000)⟩⟩, .regular ⟨.polynomial 18,[198, 207, 211, 4, 21, 193, 183],⟨areaIndex (5,7,8),true,(4811/40000)⟩⟩,
   .regular ⟨.polynomial 61,[53, 7, 196],⟨areaIndex (0,3,5),true,(36801/50000)⟩⟩, .regular ⟨.polynomial 19,[223, 2, 6],⟨areaIndex (0,3,8),true,(64589/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(64589/200000)⟩, ⟨areaIndex (0,3,5),true,(36801/50000)⟩, ⟨areaIndex (5,7,8),true,(4811/40000)⟩,
   ⟨areaIndex (0,7,8),true,(111617/1000000)⟩, ⟨areaIndex (1,4,8),true,(48327/250000)⟩, ⟨areaIndex (0,4,8),true,(194877/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(242517/1000000)⟩, ⟨areaIndex (3,7,8),true,(14791/125000)⟩, ⟨areaIndex (1,5,8),true,(84893/250000)⟩,
   ⟨areaIndex (0,5,8),true,(161493/500000)⟩, ⟨areaIndex (0,2,7),true,(164757/1000000)⟩, ⟨areaIndex (1,7,9),true,(175737/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 49,[13, 12, 206],⟨areaIndex (1,2,4),true,(469287/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 211, 203],⟨areaIndex (1,2,8),true,(175897/500000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 212, 9],⟨areaIndex (1,3,8),true,(70711/200000)⟩⟩, .regular ⟨.polynomial 57,[213, 14, 17],⟨areaIndex (1,8,9),true,(48437/125000)⟩⟩,
   .regular ⟨.polynomial 58,[21, 209, 20],⟨areaIndex (2,3,4),true,(49607/100000)⟩⟩, .regular ⟨.polynomial 25,[208, 207, 7],⟨areaIndex (2,5,8),true,(12251/40000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 13, 202],⟨areaIndex (3,4,7),true,(20017/62500)⟩⟩, .regular ⟨.polynomial 50,[203, 201, 21],⟨areaIndex (4,7,9),true,(304759/1000000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 40] ⟨areaIndex (1,2,3),true,(82519/500000)⟩, .regular ⟨.polynomial 29,[36],⟨areaIndex (3,4,5),false,(284269/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (2,4,5),false,(50393/100000)⟩⟩, .regular ⟨.polynomial 30,[32],⟨areaIndex (2,3,4),false,(134779/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(134779/200000)⟩, ⟨areaIndex (2,4,5),false,(50393/100000)⟩, ⟨areaIndex (3,4,5),false,(284269/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(82519/500000)⟩, ⟨areaIndex (4,7,9),true,(304759/1000000)⟩, ⟨areaIndex (3,4,7),true,(20017/62500)⟩,
   ⟨areaIndex (2,5,8),true,(12251/40000)⟩, ⟨areaIndex (2,3,4),true,(49607/100000)⟩, ⟨areaIndex (1,8,9),true,(48437/125000)⟩,
   ⟨areaIndex (1,3,8),true,(70711/200000)⟩, ⟨areaIndex (1,2,8),true,(175897/500000)⟩, ⟨areaIndex (1,2,4),true,(469287/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[204, 5, 47, 236, 246, 230],⟨areaIndex (1,3,7),true,(14273/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[205, 6, 48, 237, 204, 214],⟨areaIndex (3,5,7),false,(31897/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[205, 212, 23, 14, 205],⟨areaIndex (0,5,8),false,(7253/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[206, 213, 24, 15, 248, 201, 229],⟨areaIndex (1,4,8),false,(367121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[207, 214, 25, 16, 245, 43],⟨areaIndex (2,3,8),true,(148247/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[208, 215, 26, 17, 46, 218],⟨areaIndex (3,4,8),true,(27313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[52, 220, 228, 31, 232, 39, 215],⟨areaIndex (4,5,7),true,(35077/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[51, 26, 229, 6, 252, 48, 24],⟨areaIndex (0,4,7),true,(239241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[52, 27, 230, 7, 252, 21, 29],⟨areaIndex (0,5,7),true,(263559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 3, 226, 4, 211, 210],⟨areaIndex (1,2,8),false,(159699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[171, 220, 16, 5, 251, 213],⟨areaIndex (0,3,8),false,(459817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[172, 221, 17, 6, 14, 208],⟨areaIndex (1,3,8),false,(537361/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(537361/1000000)⟩, ⟨areaIndex (0,3,8),false,(459817/1000000)⟩, ⟨areaIndex (1,2,8),false,(159699/250000)⟩,
   ⟨areaIndex (0,5,7),true,(263559/1000000)⟩, ⟨areaIndex (0,4,7),true,(239241/1000000)⟩, ⟨areaIndex (4,5,7),true,(35077/250000)⟩,
   ⟨areaIndex (3,4,8),true,(27313/250000)⟩, ⟨areaIndex (2,3,8),true,(148247/500000)⟩, ⟨areaIndex (1,4,8),false,(367121/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(7253/15625)⟩, ⟨areaIndex (3,5,7),false,(31897/62500)⟩, ⟨areaIndex (1,3,7),true,(14273/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 5, 227, 230, 12, 14],⟨areaIndex (3,4,7),false,(477623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[0, 221, 32, 7, 259, 258, 162],⟨areaIndex (0,1,8),true,(115399/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[29, 222],⟨areaIndex (0,3,4),true,(711467/1000000)⟩⟩, .regular ⟨.polynomial 51,[229, 34],⟨areaIndex (2,3,5),true,(359089/500000)⟩⟩,
   .regular ⟨.polynomial 52,[38, 8, 234],⟨areaIndex (0,2,4),true,(248499/500000)⟩⟩, .regular ⟨.polynomial 34,[221, 253, 9],⟨areaIndex (3,4,7),false,(237503/500000)⟩⟩,
   .regular ⟨.polynomial 0,[30, 39, 228],⟨areaIndex (0,3,5),true,(738931/1000000)⟩⟩, .regular ⟨.polynomial 53,[28, 39, 229],⟨areaIndex (1,3,5),true,(786127/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 242, 39],⟨areaIndex (1,3,8),true,(177029/500000)⟩⟩, .regular ⟨.polynomial 38,[16, 238, 15],⟨areaIndex (2,3,4),true,(249373/500000)⟩⟩,
   .regular ⟨.polynomial 39,[240, 237, 15],⟨areaIndex (2,4,5),true,(81577/250000)⟩⟩, .regular ⟨.polynomial 41,[17, 42, 231],⟨areaIndex (3,4,7),true,(16029/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(16029/50000)⟩, ⟨areaIndex (2,4,5),true,(81577/250000)⟩, ⟨areaIndex (2,3,4),true,(249373/500000)⟩,
   ⟨areaIndex (1,3,8),true,(177029/500000)⟩, ⟨areaIndex (1,3,5),true,(786127/1000000)⟩, ⟨areaIndex (0,3,5),true,(738931/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(237503/500000)⟩, ⟨areaIndex (0,2,4),true,(248499/500000)⟩, ⟨areaIndex (2,3,5),true,(359089/500000)⟩,
   ⟨areaIndex (0,3,4),true,(711467/1000000)⟩, ⟨areaIndex (0,1,8),true,(115399/1000000)⟩, ⟨areaIndex (3,4,7),false,(477623/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 2,[270, 0, 260, 254, 228],⟨areaIndex (1,3,7),true,(142791/1000000)⟩⟩, .regular ⟨.polynomial 3,[266, 236, 10, 245, 25],⟨areaIndex (0,3,9),true,(71213/500000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 236, 38, 239, 229],⟨areaIndex (3,4,8),true,(109301/1000000)⟩⟩, .regular ⟨.polynomial 55,[249, 233, 35, 235, 23],⟨areaIndex (7,8,9),true,(3043/25000)⟩⟩,
   .regular ⟨.polynomial 9,[242, 274, 250, 269, 38, 264, 17],⟨areaIndex (1,2,7),true,(167993/1000000)⟩⟩, .regular ⟨.polynomial 10,[237, 275, 251, 14, 45, 265, 18],⟨areaIndex (1,4,7),true,(214997/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 4, 34, 276, 254, 266, 234],⟨areaIndex (1,7,9),true,(88811/500000)⟩⟩, .regular ⟨.polynomial 47,[272, 253, 49, 17, 267, 41, 19],⟨areaIndex (0,2,7),true,(84223/500000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 249, 242, 15, 44, 9, 32],⟨areaIndex (0,5,8),true,(40867/125000)⟩⟩, .regular ⟨.polynomial 56,[13, 250, 243, 44, 12, 10, 33],⟨areaIndex (1,5,8),true,(34469/100000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 251, 256, 12, 13, 252, 235],⟨areaIndex (3,7,8),true,(23867/200000)⟩⟩, .regular ⟨.polynomial 16,[16, 249, 245, 3, 47, 250, 32],⟨areaIndex (2,3,7),true,(61623/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(61623/250000)⟩, ⟨areaIndex (3,7,8),true,(23867/200000)⟩, ⟨areaIndex (1,5,8),true,(34469/100000)⟩,
   ⟨areaIndex (0,5,8),true,(40867/125000)⟩, ⟨areaIndex (0,2,7),true,(84223/500000)⟩, ⟨areaIndex (1,7,9),true,(88811/500000)⟩,
   ⟨areaIndex (1,4,7),true,(214997/1000000)⟩, ⟨areaIndex (1,2,7),true,(167993/1000000)⟩, ⟨areaIndex (7,8,9),true,(3043/25000)⟩,
   ⟨areaIndex (3,4,8),true,(109301/1000000)⟩, ⟨areaIndex (0,3,9),true,(71213/500000)⟩, ⟨areaIndex (1,3,7),true,(142791/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 59,[28, 246, 244, 17, 51, 249, 34],⟨areaIndex (0,4,8),true,(198589/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 247, 245, 17, 259, 250, 35],⟨areaIndex (1,4,8),true,(199379/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[284, 246, 23, 260, 283, 3, 236],⟨areaIndex (0,7,8),true,(111807/1000000)⟩⟩, .regular ⟨.polynomial 18,[252, 261, 265, 4, 19, 247, 237],⟨areaIndex (5,7,8),true,(122419/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[52, 7, 250],⟨areaIndex (0,3,5),true,(742881/1000000)⟩⟩, .regular ⟨.polynomial 19,[277, 2, 6],⟨areaIndex (0,3,8),true,(162071/500000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 12, 260],⟨areaIndex (1,2,4),true,(47599/100000)⟩⟩, .regular ⟨.polynomial 20,[14, 265, 257],⟨areaIndex (1,2,8),true,(353993/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[23, 10, 254],⟨areaIndex (1,3,5),true,(197937/250000)⟩⟩, .regular ⟨.polynomial 22,[20, 267, 10],⟨areaIndex (1,3,8),true,(177563/500000)⟩⟩,
   .regular ⟨.polynomial 57,[268, 15, 18],⟨areaIndex (1,8,9),true,(196171/500000)⟩⟩, .regular ⟨.polynomial 25,[262, 261, 7],⟨areaIndex (2,5,8),true,(308419/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(308419/1000000)⟩, ⟨areaIndex (1,8,9),true,(196171/500000)⟩, ⟨areaIndex (1,3,8),true,(177563/500000)⟩,
   ⟨areaIndex (1,3,5),true,(197937/250000)⟩, ⟨areaIndex (1,2,8),true,(353993/1000000)⟩, ⟨areaIndex (1,2,4),true,(47599/100000)⟩,
   ⟨areaIndex (0,3,8),true,(162071/500000)⟩, ⟨areaIndex (0,3,5),true,(742881/1000000)⟩, ⟨areaIndex (5,7,8),true,(122419/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(111807/1000000)⟩, ⟨areaIndex (1,4,8),true,(199379/1000000)⟩, ⟨areaIndex (0,4,8),true,(198589/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[21, 13, 256],⟨areaIndex (3,4,7),true,(80409/250000)⟩⟩, .regular ⟨.polynomial 27,[259, 14, 9],⟨areaIndex (3,5,7),true,(167377/500000)⟩⟩,
   .regular ⟨.polynomial 50,[258, 256, 22],⟨areaIndex (4,7,9),true,(7693/25000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 39] ⟨areaIndex (1,2,3),true,(168047/1000000)⟩,
   .regular ⟨.polynomial 30,[29],⟨areaIndex (2,3,4),false,(168423/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[257, 4, 45, 289, 256, 266],⟨areaIndex (3,5,7),false,(507183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[257, 4, 45, 290, 300, 9],⟨areaIndex (1,3,7),true,(71921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[258, 265, 22, 13, 258],⟨areaIndex (0,5,8),false,(92599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[259, 266, 23, 14, 301, 254, 282],⟨areaIndex (1,4,8),false,(91429/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[260, 267, 24, 15, 298, 41],⟨areaIndex (2,3,8),true,(4662/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[261, 268, 25, 16, 43, 271],⟨areaIndex (3,4,8),true,(27357/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[49, 273, 281, 30, 285, 36, 268],⟨areaIndex (4,5,7),true,(35097/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(35097/250000)⟩, ⟨areaIndex (3,4,8),true,(27357/250000)⟩, ⟨areaIndex (2,3,8),true,(4662/15625)⟩,
   ⟨areaIndex (1,4,8),false,(91429/250000)⟩, ⟨areaIndex (0,5,8),false,(92599/200000)⟩, ⟨areaIndex (1,3,7),true,(71921/500000)⟩,
   ⟨areaIndex (3,5,7),false,(507183/1000000)⟩, ⟨areaIndex (2,3,4),false,(168423/250000)⟩, ⟨areaIndex (1,2,3),true,(168047/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(7693/25000)⟩, ⟨areaIndex (3,5,7),true,(167377/500000)⟩, ⟨areaIndex (3,4,7),true,(80409/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[48, 25, 282, 5, 305, 45, 23],⟨areaIndex (0,4,7),true,(9671/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[49, 26, 283, 6, 305, 20, 28],⟨areaIndex (0,5,7),true,(134047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 3, 279, 4, 264, 263],⟨areaIndex (1,2,8),false,(79819/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[224, 273, 15, 5, 304, 266],⟨areaIndex (0,3,8),false,(457737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[225, 274, 16, 6, 12, 261],⟨areaIndex (1,3,8),false,(66839/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[47, 273, 30, 6, 311, 310, 214],⟨areaIndex (0,1,8),true,(57761/500000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 274],⟨areaIndex (0,3,4),true,(711657/1000000)⟩⟩, .regular ⟨.polynomial 51,[281, 32],⟨areaIndex (2,3,5),true,(143837/200000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 7, 286],⟨areaIndex (0,2,4),true,(503221/1000000)⟩⟩, .regular ⟨.polynomial 34,[273, 305, 8],⟨areaIndex (3,4,7),false,(59059/125000)⟩⟩,
   .regular ⟨.polynomial 0,[28, 37, 280],⟨areaIndex (0,3,5),true,(372039/500000)⟩⟩, .regular ⟨.polynomial 53,[25, 37, 281],⟨areaIndex (1,3,5),true,(49551/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(49551/62500)⟩, ⟨areaIndex (0,3,5),true,(372039/500000)⟩, ⟨areaIndex (3,4,7),false,(59059/125000)⟩,
   ⟨areaIndex (0,2,4),true,(503221/1000000)⟩, ⟨areaIndex (2,3,5),true,(143837/200000)⟩, ⟨areaIndex (0,3,4),true,(711657/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(57761/500000)⟩, ⟨areaIndex (1,3,8),false,(66839/125000)⟩, ⟨areaIndex (0,3,8),false,(457737/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(79819/125000)⟩, ⟨areaIndex (0,5,7),true,(134047/500000)⟩, ⟨areaIndex (0,4,7),true,(9671/40000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[17, 294, 37],⟨areaIndex (1,3,8),true,(356177/1000000)⟩⟩, .regular ⟨.polynomial 63,[43, 42, 22],⟨areaIndex (1,4,9),true,(700339/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 291, 15],⟨areaIndex (2,3,4),true,(125199/250000)⟩⟩, .regular ⟨.polynomial 39,[293, 290, 15],⟨areaIndex (2,4,5),true,(81597/250000)⟩⟩,
   .regular ⟨.polynomial 64,[322, 26, 312, 4, 279],⟨areaIndex (1,3,7),true,(28791/200000)⟩⟩, .regular ⟨.polynomial 3,[318, 288, 10, 297, 24],⟨areaIndex (0,3,9),true,(28499/200000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 288, 36, 291, 281],⟨areaIndex (3,4,8),true,(13681/125000)⟩⟩, .regular ⟨.polynomial 55,[301, 285, 32, 287, 22],⟨areaIndex (7,8,9),true,(6171/50000)⟩⟩,
   .regular ⟨.polynomial 9,[294, 326, 302, 321, 36, 316, 16],⟨areaIndex (1,2,7),true,(169203/1000000)⟩⟩, .regular ⟨.polynomial 10,[289, 327, 303, 14, 43, 317, 17],⟨areaIndex (1,4,7),true,(108623/500000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 4, 31, 328, 8, 318, 286],⟨areaIndex (1,7,9),true,(44837/250000)⟩⟩, .regular ⟨.polynomial 47,[324, 305, 47, 17, 319, 39, 18],⟨areaIndex (0,2,7),true,(85289/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(85289/500000)⟩, ⟨areaIndex (1,7,9),true,(44837/250000)⟩, ⟨areaIndex (1,4,7),true,(108623/500000)⟩,
   ⟨areaIndex (1,2,7),true,(169203/1000000)⟩, ⟨areaIndex (7,8,9),true,(6171/50000)⟩, ⟨areaIndex (3,4,8),true,(13681/125000)⟩,
   ⟨areaIndex (0,3,9),true,(28499/200000)⟩, ⟨areaIndex (1,3,7),true,(28791/200000)⟩, ⟨areaIndex (2,4,5),true,(81597/250000)⟩,
   ⟨areaIndex (2,3,4),true,(125199/250000)⟩, ⟨areaIndex (1,4,9),true,(700339/1000000)⟩, ⟨areaIndex (1,3,8),true,(356177/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 14,[13, 301, 294, 15, 42, 8, 31],⟨areaIndex (0,5,8),true,(164611/500000)⟩⟩, .regular ⟨.polynomial 56,[13, 302, 295, 42, 12, 9, 32],⟨areaIndex (1,5,8),true,(5433/15625)⟩⟩,
   .regular ⟨.polynomial 15,[9, 303, 308, 11, 13, 304, 287],⟨areaIndex (3,7,8),true,(59987/500000)⟩⟩, .regular ⟨.polynomial 16,[16, 301, 297, 3, 45, 302, 31],⟨areaIndex (2,3,7),true,(3888/15625)⟩⟩,
   .regular ⟨.polynomial 59,[27, 298, 296, 17, 49, 301, 34],⟨areaIndex (0,4,8),true,(201273/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 299, 297, 17, 311, 302, 35],⟨areaIndex (1,4,8),true,(202263/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[336, 298, 23, 312, 335, 3, 288],⟨areaIndex (0,7,8),true,(27979/250000)⟩⟩, .regular ⟨.polynomial 18,[304, 313, 317, 4, 19, 299, 289],⟨areaIndex (5,7,8),true,(30823/250000)⟩⟩,
   .regular ⟨.polynomial 61,[50, 7, 302],⟨areaIndex (0,3,5),true,(186591/250000)⟩⟩, .regular ⟨.polynomial 19,[329, 2, 6],⟨areaIndex (0,3,8),true,(32489/100000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 12, 312],⟨areaIndex (1,2,4),true,(479449/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 317, 309],⟨areaIndex (1,2,8),true,(355203/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(355203/1000000)⟩, ⟨areaIndex (1,2,4),true,(479449/1000000)⟩, ⟨areaIndex (0,3,8),true,(32489/100000)⟩,
   ⟨areaIndex (0,3,5),true,(186591/250000)⟩, ⟨areaIndex (5,7,8),true,(30823/250000)⟩, ⟨areaIndex (0,7,8),true,(27979/250000)⟩,
   ⟨areaIndex (1,4,8),true,(202263/1000000)⟩, ⟨areaIndex (0,4,8),true,(201273/1000000)⟩, ⟨areaIndex (2,3,7),true,(3888/15625)⟩,
   ⟨areaIndex (3,7,8),true,(59987/500000)⟩, ⟨areaIndex (1,5,8),true,(5433/15625)⟩, ⟨areaIndex (0,5,8),true,(164611/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 62,[23, 10, 306],⟨areaIndex (1,3,5),true,(796889/1000000)⟩⟩, .regular ⟨.polynomial 22,[20, 319, 10],⟨areaIndex (1,3,8),true,(356929/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[320, 15, 18],⟨areaIndex (1,8,9),true,(49471/125000)⟩⟩, .regular ⟨.polynomial 25,[314, 313, 7],⟨areaIndex (2,5,8),true,(77323/250000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 13, 308],⟨areaIndex (3,4,7),true,(161211/500000)⟩⟩, .regular ⟨.polynomial 27,[311, 14, 9],⟨areaIndex (3,5,7),true,(168133/500000)⟩⟩,
   .regular ⟨.polynomial 50,[310, 308, 22],⟨areaIndex (4,7,9),true,(15471/50000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 38] ⟨areaIndex (1,2,3),true,(169541/1000000)⟩,
   .regular ⟨.polynomial 30,[28],⟨areaIndex (2,3,4),false,(168403/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[309, 4, 44, 341, 308, 318],⟨areaIndex (3,5,7),false,(25221/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[309, 4, 44, 342, 352, 9],⟨areaIndex (1,3,7),true,(144657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[310, 317, 22, 13, 310],⟨areaIndex (0,5,8),false,(462247/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(462247/1000000)⟩, ⟨areaIndex (1,3,7),true,(144657/1000000)⟩, ⟨areaIndex (3,5,7),false,(25221/50000)⟩,
   ⟨areaIndex (2,3,4),false,(168403/250000)⟩, ⟨areaIndex (1,2,3),true,(169541/1000000)⟩, ⟨areaIndex (4,7,9),true,(15471/50000)⟩,
   ⟨areaIndex (3,5,7),true,(168133/500000)⟩, ⟨areaIndex (3,4,7),true,(161211/500000)⟩, ⟨areaIndex (2,5,8),true,(77323/250000)⟩,
   ⟨areaIndex (1,8,9),true,(49471/125000)⟩, ⟨areaIndex (1,3,8),true,(356929/1000000)⟩, ⟨areaIndex (1,3,5),true,(796889/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[311, 318, 23, 14, 353, 306, 334],⟨areaIndex (1,4,8),false,(364837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[312, 319, 24, 15, 350, 41],⟨areaIndex (2,3,8),true,(5987/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[313, 320, 25, 16, 43, 323],⟨areaIndex (3,4,8),true,(109527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[48, 325, 333, 30, 337, 35, 320],⟨areaIndex (4,5,7),true,(70209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[47, 25, 334, 5, 357, 45, 23],⟨areaIndex (0,4,7),true,(60819/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[48, 26, 335, 6, 357, 20, 28],⟨areaIndex (0,5,7),true,(135271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 3, 331, 4, 316, 315],⟨areaIndex (1,2,8),false,(319211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[276, 325, 15, 5, 356, 318],⟨areaIndex (0,3,8),false,(45689/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[277, 326, 16, 6, 12, 313],⟨areaIndex (1,3,8),false,(106721/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[47, 325, 30, 6, 363, 362, 266],⟨areaIndex (0,1,8),true,(115631/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 326],⟨areaIndex (0,3,4),true,(355883/500000)⟩⟩, .regular ⟨.polynomial 51,[333, 32],⟨areaIndex (2,3,5),true,(44989/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(44989/62500)⟩, ⟨areaIndex (0,3,4),true,(355883/500000)⟩, ⟨areaIndex (0,1,8),true,(115631/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(106721/200000)⟩, ⟨areaIndex (0,3,8),false,(45689/100000)⟩, ⟨areaIndex (1,2,8),false,(319211/500000)⟩,
   ⟨areaIndex (0,5,7),true,(135271/500000)⟩, ⟨areaIndex (0,4,7),true,(60819/250000)⟩, ⟨areaIndex (4,5,7),true,(70209/500000)⟩,
   ⟨areaIndex (3,4,8),true,(109527/1000000)⟩, ⟨areaIndex (2,3,8),true,(5987/20000)⟩, ⟨areaIndex (1,4,8),false,(364837/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 52,[36, 7, 338],⟨areaIndex (0,2,4),true,(253427/500000)⟩⟩, .regular ⟨.polynomial 34,[325, 357, 8],⟨areaIndex (3,4,7),false,(470971/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[28, 37, 332],⟨areaIndex (0,3,5),true,(93389/125000)⟩⟩, .regular ⟨.polynomial 53,[25, 37, 333],⟨areaIndex (1,3,5),true,(797641/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 346, 37],⟨areaIndex (1,3,8),true,(357631/1000000)⟩⟩, .regular ⟨.polynomial 63,[43, 42, 22],⟨areaIndex (1,4,9),true,(353007/500000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 343, 15],⟨areaIndex (2,3,4),true,(501877/1000000)⟩⟩, .regular ⟨.polynomial 39,[345, 342, 15],⟨areaIndex (2,4,5),true,(163209/500000)⟩⟩,
   .regular ⟨.polynomial 64,[374, 26, 364, 4, 331],⟨areaIndex (1,3,7),true,(4523/31250)⟩⟩, .regular ⟨.polynomial 3,[370, 340, 10, 349, 24],⟨areaIndex (0,3,9),true,(142527/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 340, 36, 343, 333],⟨areaIndex (3,4,8),true,(54769/500000)⟩⟩, .regular ⟨.polynomial 55,[353, 337, 32, 339, 22],⟨areaIndex (7,8,9),true,(124591/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(124591/1000000)⟩, ⟨areaIndex (3,4,8),true,(54769/500000)⟩, ⟨areaIndex (0,3,9),true,(142527/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(4523/31250)⟩, ⟨areaIndex (2,4,5),true,(163209/500000)⟩, ⟨areaIndex (2,3,4),true,(501877/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(353007/500000)⟩, ⟨areaIndex (1,3,8),true,(357631/1000000)⟩, ⟨areaIndex (1,3,5),true,(797641/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(93389/125000)⟩, ⟨areaIndex (3,4,7),false,(470971/1000000)⟩, ⟨areaIndex (0,2,4),true,(253427/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 9,[346, 378, 354, 373, 36, 368, 16],⟨areaIndex (1,2,7),true,(169763/1000000)⟩⟩, .regular ⟨.polynomial 10,[341, 379, 355, 14, 43, 369, 17],⟨areaIndex (1,4,7),true,(109129/500000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 4, 31, 380, 8, 370, 338],⟨areaIndex (1,7,9),true,(180523/1000000)⟩⟩, .regular ⟨.polynomial 47,[376, 357, 47, 17, 371, 39, 18],⟨areaIndex (0,2,7),true,(1717/10000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 353, 346, 15, 42, 8, 31],⟨areaIndex (0,5,8),true,(330559/1000000)⟩⟩, .regular ⟨.polynomial 56,[13, 354, 347, 42, 12, 9, 32],⟨areaIndex (1,5,8),true,(349617/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 355, 360, 11, 13, 356, 339],⟨areaIndex (3,7,8),true,(30093/250000)⟩⟩, .regular ⟨.polynomial 16,[16, 353, 349, 3, 45, 354, 31],⟨areaIndex (2,3,7),true,(250221/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[27, 350, 348, 17, 49, 353, 34],⟨areaIndex (0,4,8),true,(203231/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 351, 349, 17, 363, 354, 35],⟨areaIndex (1,4,8),true,(204447/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[388, 350, 23, 364, 387, 3, 340],⟨areaIndex (0,7,8),true,(111983/1000000)⟩⟩, .regular ⟨.polynomial 18,[356, 365, 369, 4, 19, 351, 341],⟨areaIndex (5,7,8),true,(123907/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(123907/1000000)⟩, ⟨areaIndex (0,7,8),true,(111983/1000000)⟩, ⟨areaIndex (1,4,8),true,(204447/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(203231/1000000)⟩, ⟨areaIndex (2,3,7),true,(250221/1000000)⟩, ⟨areaIndex (3,7,8),true,(30093/250000)⟩,
   ⟨areaIndex (1,5,8),true,(349617/1000000)⟩, ⟨areaIndex (0,5,8),true,(330559/1000000)⟩, ⟨areaIndex (0,2,7),true,(1717/10000)⟩,
   ⟨areaIndex (1,7,9),true,(180523/1000000)⟩, ⟨areaIndex (1,4,7),true,(109129/500000)⟩, ⟨areaIndex (1,2,7),true,(169763/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 61,[50, 7, 354],⟨areaIndex (0,3,5),true,(748449/1000000)⟩⟩, .regular ⟨.polynomial 19,[381, 2, 6],⟨areaIndex (0,3,8),true,(65071/200000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 12, 364],⟨areaIndex (1,2,4),true,(481021/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 369, 361],⟨areaIndex (1,2,8),true,(355763/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[23, 10, 358],⟨areaIndex (1,3,5),true,(100031/125000)⟩⟩, .regular ⟨.polynomial 22,[20, 371, 10],⟨areaIndex (1,3,8),true,(89527/250000)⟩⟩,
   .regular ⟨.polynomial 57,[372, 15, 18],⟨areaIndex (1,8,9),true,(199057/500000)⟩⟩, .regular ⟨.polynomial 25,[366, 365, 7],⟨areaIndex (2,5,8),true,(309907/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 13, 360],⟨areaIndex (3,4,7),true,(32291/100000)⟩⟩, .regular ⟨.polynomial 27,[363, 14, 9],⟨areaIndex (3,5,7),true,(337279/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[362, 360, 22],⟨areaIndex (4,7,9),true,(310591/1000000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 38] ⟨areaIndex (1,2,3),true,(85097/500000)⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(85097/500000)⟩, ⟨areaIndex (4,7,9),true,(310591/1000000)⟩, ⟨areaIndex (3,5,7),true,(337279/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(32291/100000)⟩, ⟨areaIndex (2,5,8),true,(309907/1000000)⟩, ⟨areaIndex (1,8,9),true,(199057/500000)⟩,
   ⟨areaIndex (1,3,8),true,(89527/250000)⟩, ⟨areaIndex (1,3,5),true,(100031/125000)⟩, ⟨areaIndex (1,2,8),true,(355763/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(481021/1000000)⟩, ⟨areaIndex (0,3,8),true,(65071/200000)⟩, ⟨areaIndex (0,3,5),true,(748449/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[28],⟨areaIndex (2,3,4),false,(336791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[361, 4, 44, 393, 360, 370],⟨areaIndex (3,5,7),false,(502783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[361, 4, 44, 394, 404, 9],⟨areaIndex (1,3,7),true,(72597/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[362, 369, 22, 13, 362],⟨areaIndex (0,5,8),false,(230891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[363, 370, 23, 14, 405, 358, 386],⟨areaIndex (1,4,8),false,(364291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[364, 371, 24, 15, 402, 41],⟨areaIndex (2,3,8),true,(299967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[365, 372, 25, 16, 43, 375],⟨areaIndex (3,4,8),true,(109587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[48, 377, 385, 30, 389, 35, 372],⟨areaIndex (4,5,7),true,(8777/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[47, 25, 386, 5, 409, 45, 23],⟨areaIndex (0,4,7),true,(9767/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[48, 26, 387, 6, 409, 20, 28],⟨areaIndex (0,5,7),true,(87/320)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 3, 383, 4, 368, 367],⟨areaIndex (1,2,8),false,(638347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[328, 377, 15, 5, 408, 370],⟨areaIndex (0,3,8),false,(456293/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(456293/1000000)⟩, ⟨areaIndex (1,2,8),false,(638347/1000000)⟩, ⟨areaIndex (0,5,7),true,(87/320)⟩,
   ⟨areaIndex (0,4,7),true,(9767/40000)⟩, ⟨areaIndex (4,5,7),true,(8777/62500)⟩, ⟨areaIndex (3,4,8),true,(109587/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(299967/1000000)⟩, ⟨areaIndex (1,4,8),false,(364291/1000000)⟩, ⟨areaIndex (0,5,8),false,(230891/500000)⟩,
   ⟨areaIndex (1,3,7),true,(72597/500000)⟩, ⟨areaIndex (3,5,7),false,(502783/1000000)⟩, ⟨areaIndex (2,3,4),false,(336791/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[329, 378, 16, 6, 12, 365],⟨areaIndex (1,3,8),false,(532867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[47, 377, 30, 6, 415, 414, 318],⟨areaIndex (0,1,8),true,(7231/62500)⟩⟩,
   .regular ⟨.polynomial 31,[27, 378],⟨areaIndex (0,3,4),true,(711833/1000000)⟩⟩, .regular ⟨.polynomial 51,[385, 32],⟨areaIndex (2,3,5),true,(360111/500000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 7, 390],⟨areaIndex (0,2,4),true,(4071/8000)⟩⟩, .regular ⟨.polynomial 34,[377, 409, 8],⟨areaIndex (3,4,7),false,(58759/125000)⟩⟩,
   .regular ⟨.polynomial 0,[28, 37, 384],⟨areaIndex (0,3,5),true,(374457/500000)⟩⟩, .regular ⟨.polynomial 53,[25, 37, 385],⟨areaIndex (1,3,5),true,(32029/40000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 398, 37],⟨areaIndex (1,3,8),true,(179283/500000)⟩⟩, .regular ⟨.polynomial 63,[43, 42, 22],⟨areaIndex (1,4,9),true,(177343/250000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 395, 15],⟨areaIndex (2,3,4),true,(251277/500000)⟩⟩, .regular ⟨.polynomial 39,[397, 394, 15],⟨areaIndex (2,4,5),true,(10201/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(10201/31250)⟩, ⟨areaIndex (2,3,4),true,(251277/500000)⟩, ⟨areaIndex (1,4,9),true,(177343/250000)⟩,
   ⟨areaIndex (1,3,8),true,(179283/500000)⟩, ⟨areaIndex (1,3,5),true,(32029/40000)⟩, ⟨areaIndex (0,3,5),true,(374457/500000)⟩,
   ⟨areaIndex (3,4,7),false,(58759/125000)⟩, ⟨areaIndex (0,2,4),true,(4071/8000)⟩, ⟨areaIndex (2,3,5),true,(360111/500000)⟩,
   ⟨areaIndex (0,3,4),true,(711833/1000000)⟩, ⟨areaIndex (0,1,8),true,(7231/62500)⟩, ⟨areaIndex (1,3,8),false,(532867/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 64,[426, 26, 416, 4, 383],⟨areaIndex (1,3,7),true,(36311/250000)⟩⟩, .regular ⟨.polynomial 3,[422, 392, 10, 401, 24],⟨areaIndex (0,3,9),true,(71271/500000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 392, 36, 395, 385],⟨areaIndex (3,4,8),true,(54797/500000)⟩⟩, .regular ⟨.polynomial 55,[405, 389, 32, 391, 22],⟨areaIndex (7,8,9),true,(1959/15625)⟩⟩,
   .regular ⟨.polynomial 9,[398, 430, 406, 425, 36, 420, 16],⟨areaIndex (1,2,7),true,(170099/1000000)⟩⟩, .regular ⟨.polynomial 10,[393, 431, 407, 14, 43, 421, 17],⟨areaIndex (1,4,7),true,(109501/500000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 4, 31, 432, 8, 422, 390],⟨areaIndex (1,7,9),true,(7251/40000)⟩⟩, .regular ⟨.polynomial 47,[428, 409, 47, 17, 423, 39, 18],⟨areaIndex (0,2,7),true,(10773/62500)⟩⟩,
   .regular ⟨.polynomial 14,[13, 405, 398, 15, 42, 8, 31],⟨areaIndex (0,5,8),true,(165667/500000)⟩⟩, .regular ⟨.polynomial 56,[13, 406, 399, 42, 12, 9, 32],⟨areaIndex (1,5,8),true,(21921/62500)⟩⟩,
   .regular ⟨.polynomial 15,[9, 407, 412, 11, 13, 408, 391],⟨areaIndex (3,7,8),true,(60313/500000)⟩⟩, .regular ⟨.polynomial 16,[16, 405, 401, 3, 45, 406, 31],⟨areaIndex (2,3,7),true,(31383/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(31383/125000)⟩, ⟨areaIndex (3,7,8),true,(60313/500000)⟩, ⟨areaIndex (1,5,8),true,(21921/62500)⟩,
   ⟨areaIndex (0,5,8),true,(165667/500000)⟩, ⟨areaIndex (0,2,7),true,(10773/62500)⟩, ⟨areaIndex (1,7,9),true,(7251/40000)⟩,
   ⟨areaIndex (1,4,7),true,(109501/500000)⟩, ⟨areaIndex (1,2,7),true,(170099/1000000)⟩, ⟨areaIndex (7,8,9),true,(1959/15625)⟩,
   ⟨areaIndex (3,4,8),true,(54797/500000)⟩, ⟨areaIndex (0,3,9),true,(71271/500000)⟩, ⟨areaIndex (1,3,7),true,(36311/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 59,[27, 402, 400, 17, 49, 405, 34],⟨areaIndex (0,4,8),true,(40881/200000)⟩⟩, .regular ⟨.polynomial 60,[7, 403, 401, 17, 415, 406, 35],⟨areaIndex (1,4,8),true,(205821/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[440, 402, 23, 416, 439, 3, 392],⟨areaIndex (0,7,8),true,(4481/40000)⟩⟩, .regular ⟨.polynomial 18,[408, 417, 421, 4, 19, 403, 393],⟨areaIndex (5,7,8),true,(124301/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[50, 7, 406],⟨areaIndex (0,3,5),true,(749689/1000000)⟩⟩, .regular ⟨.polynomial 61,[400, 8, 407],⟨areaIndex (0,3,8),false,(455803/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[434, 3, 7],⟨areaIndex (0,3,8),true,(325651/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 13, 417],⟨areaIndex (1,2,4),true,(482101/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 422, 414],⟨areaIndex (1,2,8),true,(356099/1000000)⟩⟩, .regular ⟨.polynomial 62,[24, 11, 411],⟨areaIndex (1,3,5),true,(401151/500000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 424, 11],⟨areaIndex (1,3,8),true,(35887/100000)⟩⟩, .regular ⟨.polynomial 57,[425, 16, 19],⟨areaIndex (1,8,9),true,(399651/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(399651/1000000)⟩, ⟨areaIndex (1,3,8),true,(35887/100000)⟩, ⟨areaIndex (1,3,5),true,(401151/500000)⟩,
   ⟨areaIndex (1,2,8),true,(356099/1000000)⟩, ⟨areaIndex (1,2,4),true,(482101/1000000)⟩, ⟨areaIndex (0,3,8),true,(325651/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(455803/1000000)⟩, ⟨areaIndex (0,3,5),true,(749689/1000000)⟩, ⟨areaIndex (5,7,8),true,(124301/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(4481/40000)⟩, ⟨areaIndex (1,4,8),true,(205821/1000000)⟩, ⟨areaIndex (0,4,8),true,(40881/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 25,[419, 418, 8],⟨areaIndex (2,5,8),true,(310301/1000000)⟩⟩, .regular ⟨.polynomial 26,[22, 14, 413],⟨areaIndex (3,4,7),true,(16161/50000)⟩⟩,
   .regular ⟨.polynomial 27,[416, 15, 10],⟨areaIndex (3,5,7),true,(337927/1000000)⟩⟩, .regular ⟨.polynomial 50,[415, 413, 23],⟨areaIndex (4,7,9),true,(19461/62500)⟩⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 39] ⟨areaIndex (1,2,3),true,(170611/1000000)⟩, .regular ⟨.polynomial 30,[29],⟨areaIndex (2,3,4),false,(21049/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[414, 4, 45, 446, 413, 423],⟨areaIndex (3,5,7),false,(501803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[414, 4, 45, 447, 457, 9],⟨areaIndex (1,3,7),true,(18191/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[415, 422, 23, 13, 457, 410, 438],⟨areaIndex (1,4,8),false,(363943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[416, 423, 24, 14, 454, 41],⟨areaIndex (2,3,8),true,(75089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[417, 424, 25, 15, 43, 427],⟨areaIndex (3,4,8),true,(54813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[48, 429, 437, 30, 441, 35, 424],⟨areaIndex (4,5,7),true,(140439/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(140439/1000000)⟩, ⟨areaIndex (3,4,8),true,(54813/500000)⟩, ⟨areaIndex (2,3,8),true,(75089/250000)⟩,
   ⟨areaIndex (1,4,8),false,(363943/1000000)⟩, ⟨areaIndex (1,3,7),true,(18191/125000)⟩, ⟨areaIndex (3,5,7),false,(501803/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(21049/31250)⟩, ⟨areaIndex (1,2,3),true,(170611/1000000)⟩, ⟨areaIndex (4,7,9),true,(19461/62500)⟩,
   ⟨areaIndex (3,5,7),true,(337927/1000000)⟩, ⟨areaIndex (3,4,7),true,(16161/50000)⟩, ⟨areaIndex (2,5,8),true,(310301/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[47, 25, 438, 4, 461, 45, 23],⟨areaIndex (0,4,7),true,(244737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[48, 26, 439, 5, 461, 20, 28],⟨areaIndex (0,5,7),true,(2727/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 3, 435, 4, 420, 419],⟨areaIndex (1,2,8),false,(638299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[380, 429, 14, 5, 10, 416],⟨areaIndex (1,3,8),false,(266197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[46, 428, 29, 5, 466, 465, 369],⟨areaIndex (0,1,8),true,(14467/125000)⟩⟩, .regular ⟨.polynomial 31,[26, 429],⟨areaIndex (0,3,4),true,(1139/1600)⟩⟩,
   .regular ⟨.polynomial 51,[436, 31],⟨areaIndex (2,3,5),true,(180119/250000)⟩⟩, .regular ⟨.polynomial 52,[35, 6, 441],⟨areaIndex (0,2,4),true,(102021/200000)⟩⟩,
   .regular ⟨.polynomial 0,[25, 35, 434],⟨areaIndex (0,3,5),true,(149997/200000)⟩⟩, .regular ⟨.polynomial 53,[22, 35, 435],⟨areaIndex (1,3,5),true,(401303/500000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 448, 35],⟨areaIndex (1,3,8),true,(179577/500000)⟩⟩, .regular ⟨.polynomial 63,[41, 40, 19],⟨areaIndex (1,4,9),true,(711653/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(711653/1000000)⟩, ⟨areaIndex (1,3,8),true,(179577/500000)⟩, ⟨areaIndex (1,3,5),true,(401303/500000)⟩,
   ⟨areaIndex (0,3,5),true,(149997/200000)⟩, ⟨areaIndex (0,2,4),true,(102021/200000)⟩, ⟨areaIndex (2,3,5),true,(180119/250000)⟩,
   ⟨areaIndex (0,3,4),true,(1139/1600)⟩, ⟨areaIndex (0,1,8),true,(14467/125000)⟩, ⟨areaIndex (1,3,8),false,(266197/500000)⟩,
   ⟨areaIndex (1,2,8),false,(638299/1000000)⟩, ⟨areaIndex (0,5,7),true,(2727/10000)⟩, ⟨areaIndex (0,4,7),true,(244737/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 38,[14, 445, 13],⟨areaIndex (2,3,4),true,(251491/500000)⟩⟩, .regular ⟨.polynomial 39,[447, 444, 13],⟨areaIndex (2,4,5),true,(326439/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[476, 23, 466, 4, 433],⟨areaIndex (1,3,7),true,(3639/25000)⟩⟩, .regular ⟨.polynomial 3,[472, 442, 9, 451, 21],⟨areaIndex (0,3,9),true,(142551/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 442, 33, 445, 435],⟨areaIndex (3,4,8),true,(10963/100000)⟩⟩, .regular ⟨.polynomial 55,[455, 439, 29, 441, 20],⟨areaIndex (7,8,9),true,(125889/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[448, 480, 456, 475, 33, 470, 36],⟨areaIndex (1,2,7),true,(3407/20000)⟩⟩, .regular ⟨.polynomial 10,[443, 481, 457, 13, 41, 471, 37],⟨areaIndex (1,4,7),true,(219527/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 4, 28, 482, 8, 472, 440],⟨areaIndex (1,7,9),true,(90893/500000)⟩⟩, .regular ⟨.polynomial 47,[478, 459, 45, 16, 473, 36, 17],⟨areaIndex (0,2,7),true,(172781/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 455, 448, 14, 39, 8, 28],⟨areaIndex (0,5,8),true,(66361/200000)⟩⟩, .regular ⟨.polynomial 56,[13, 456, 449, 39, 12, 9, 29],⟨areaIndex (1,5,8),true,(351441/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(351441/1000000)⟩, ⟨areaIndex (0,5,8),true,(66361/200000)⟩, ⟨areaIndex (0,2,7),true,(172781/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(90893/500000)⟩, ⟨areaIndex (1,4,7),true,(219527/1000000)⟩, ⟨areaIndex (1,2,7),true,(3407/20000)⟩,
   ⟨areaIndex (7,8,9),true,(125889/1000000)⟩, ⟨areaIndex (3,4,8),true,(10963/100000)⟩, ⟨areaIndex (0,3,9),true,(142551/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(3639/25000)⟩, ⟨areaIndex (2,4,5),true,(326439/1000000)⟩, ⟨areaIndex (2,3,4),true,(251491/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 15,[9, 457, 462, 11, 13, 458, 441],⟨areaIndex (3,7,8),true,(60393/500000)⟩⟩, .regular ⟨.polynomial 59,[24, 451, 449, 16, 46, 454, 30],⟨areaIndex (0,4,8),true,(41023/200000)⟩⟩,
   .regular ⟨.polynomial 60,[6, 452, 450, 16, 464, 455, 31],⟨areaIndex (1,4,8),true,(206669/1000000)⟩⟩, .regular ⟨.polynomial 17,[489, 451, 21, 465, 488, 2, 441],⟨areaIndex (0,7,8),true,(28013/250000)⟩⟩,
   .regular ⟨.polynomial 18,[457, 466, 470, 3, 18, 452, 442],⟨areaIndex (5,7,8),true,(62271/500000)⟩⟩, .regular ⟨.polynomial 61,[448, 6, 455],⟨areaIndex (0,3,8),false,(113833/250000)⟩⟩,
   .regular ⟨.polynomial 19,[482, 2, 5],⟨areaIndex (0,3,8),true,(162919/500000)⟩⟩, .regular ⟨.polynomial 20,[12, 469, 461],⟨areaIndex (1,2,8),true,(7127/20000)⟩⟩,
   .regular ⟨.polynomial 21,[446, 5, 15],⟨areaIndex (1,3,8),false,(106417/200000)⟩⟩, .regular ⟨.polynomial 62,[22, 9, 459],⟨areaIndex (1,3,5),true,(160719/200000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 472, 9],⟨areaIndex (1,3,8),true,(179673/500000)⟩⟩, .regular ⟨.polynomial 57,[473, 14, 17],⟨areaIndex (1,8,9),true,(16027/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(16027/40000)⟩, ⟨areaIndex (1,3,8),true,(179673/500000)⟩, ⟨areaIndex (1,3,5),true,(160719/200000)⟩,
   ⟨areaIndex (1,3,8),false,(106417/200000)⟩, ⟨areaIndex (1,2,8),true,(7127/20000)⟩, ⟨areaIndex (0,3,8),true,(162919/500000)⟩,
   ⟨areaIndex (0,3,8),false,(113833/250000)⟩, ⟨areaIndex (5,7,8),true,(62271/500000)⟩, ⟨areaIndex (0,7,8),true,(28013/250000)⟩,
   ⟨areaIndex (1,4,8),true,(206669/1000000)⟩, ⟨areaIndex (0,4,8),true,(41023/200000)⟩, ⟨areaIndex (3,7,8),true,(60393/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 27,[462, 11, 7],⟨areaIndex (3,5,7),true,(42291/125000)⟩⟩, .regular ⟨.polynomial 50,[461, 459, 19],⟨areaIndex (4,7,9),true,(311889/1000000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 5] ⟨areaIndex (1,2,3),true,(42751/250000)⟩, .regular ⟨.polynomial 30,[25],⟨areaIndex (2,3,4),false,(673561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[459, 3, 38, 492, 502, 6],⟨areaIndex (1,3,7),true,(18217/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[460, 467, 18, 10, 502, 455, 483],⟨areaIndex (1,4,8),false,(90931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[461, 468, 19, 11, 499, 35],⟨areaIndex (2,3,8),true,(300603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[462, 469, 20, 12, 37, 472],⟨areaIndex (3,4,8),true,(2193/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[41, 474, 482, 25, 486, 30, 469],⟨areaIndex (4,5,7),true,(35111/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[459, 1, 18, 10, 459],⟨areaIndex (1,3,8),false,(106413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[0, 21, 484, 5, 507, 40, 20],⟨areaIndex (0,4,7),true,(49033/200000)⟩⟩, .regular ⟨.polynomial 31,[19, 471],⟨areaIndex (0,3,4),true,(355951/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(355951/500000)⟩, ⟨areaIndex (0,4,7),true,(49033/200000)⟩, ⟨areaIndex (1,3,8),false,(106413/200000)⟩,
   ⟨areaIndex (4,5,7),true,(35111/250000)⟩, ⟨areaIndex (3,4,8),true,(2193/20000)⟩, ⟨areaIndex (2,3,8),true,(300603/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(90931/250000)⟩, ⟨areaIndex (1,3,7),true,(18217/125000)⟩, ⟨areaIndex (2,3,4),false,(673561/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(42751/250000)⟩, ⟨areaIndex (4,7,9),true,(311889/1000000)⟩, ⟨areaIndex (3,5,7),true,(42291/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 51,[478, 23],⟨areaIndex (2,3,5),true,(180159/250000)⟩⟩, .regular ⟨.polynomial 52,[27, 2, 483],⟨areaIndex (0,2,4),true,(255473/500000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 27, 476],⟨areaIndex (0,3,5),true,(750643/1000000)⟩⟩, .regular ⟨.polynomial 53,[16, 27, 477],⟨areaIndex (1,3,5),true,(803787/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 490, 27],⟨areaIndex (1,3,8),true,(179761/500000)⟩⟩, .regular ⟨.polynomial 63,[33, 32, 15],⟨areaIndex (1,4,9),true,(356601/500000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 487, 10],⟨areaIndex (2,3,4),true,(503253/1000000)⟩⟩, .regular ⟨.polynomial 39,[489, 486, 10],⟨areaIndex (2,4,5),true,(81611/250000)⟩⟩,
   .regular ⟨.polynomial 64,[518, 19, 508, 4, 475],⟨areaIndex (1,3,7),true,(145757/1000000)⟩⟩, .regular ⟨.polynomial 3,[514, 484, 9, 493, 17],⟨areaIndex (0,3,9),true,(35639/250000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 484, 27, 487, 477],⟨areaIndex (3,4,8),true,(109653/1000000)⟩⟩, .regular ⟨.polynomial 42,[20, 486, 505, 495, 19],⟨areaIndex (1,3,9),true,(14929/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(14929/125000)⟩, ⟨areaIndex (3,4,8),true,(109653/1000000)⟩, ⟨areaIndex (0,3,9),true,(35639/250000)⟩,
   ⟨areaIndex (1,3,7),true,(145757/1000000)⟩, ⟨areaIndex (2,4,5),true,(81611/250000)⟩, ⟨areaIndex (2,3,4),true,(503253/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(356601/500000)⟩, ⟨areaIndex (1,3,8),true,(179761/500000)⟩, ⟨areaIndex (1,3,5),true,(803787/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(750643/1000000)⟩, ⟨areaIndex (0,2,4),true,(255473/500000)⟩, ⟨areaIndex (2,3,5),true,(180159/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 55,[498, 482, 24, 484, 18],⟨areaIndex (7,8,9),true,(63113/500000)⟩⟩, .regular ⟨.polynomial 9,[491, 523, 499, 518, 29, 513, 31],⟨areaIndex (1,2,7),true,(85289/500000)⟩⟩,
   .regular ⟨.polynomial 10,[486, 524, 500, 14, 35, 514, 32],⟨areaIndex (1,4,7),true,(219933/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 5, 25, 525, 9, 515, 483],⟨areaIndex (1,7,9),true,(91069/500000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 497, 490, 14, 33, 8, 24],⟨areaIndex (0,5,8),true,(83027/250000)⟩⟩, .regular ⟨.polynomial 15,[8, 498, 503, 10, 12, 499, 482],⟨areaIndex (3,7,8),true,(60443/500000)⟩⟩,
   .regular ⟨.polynomial 17,[528, 490, 18, 504, 527, 0, 480],⟨areaIndex (0,7,8),true,(28017/250000)⟩⟩, .regular ⟨.polynomial 61,[36, 2, 493],⟨areaIndex (0,3,5),true,(375473/500000)⟩⟩,
   .regular ⟨.polynomial 19,[520, 1, 2],⟨areaIndex (0,3,8),true,(162977/500000)⟩⟩, .regular ⟨.polynomial 49,[7, 6, 503],⟨areaIndex (1,2,4),true,(483511/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 508, 4],⟨areaIndex (1,3,8),true,(359643/1000000)⟩⟩, .regular ⟨.polynomial 65,[8, 7, 33],⟨areaIndex (1,4,9),true,(17849/25000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(17849/25000)⟩, ⟨areaIndex (1,3,8),true,(359643/1000000)⟩, ⟨areaIndex (1,2,4),true,(483511/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(162977/500000)⟩, ⟨areaIndex (0,3,5),true,(375473/500000)⟩, ⟨areaIndex (0,7,8),true,(28017/250000)⟩,
   ⟨areaIndex (3,7,8),true,(60443/500000)⟩, ⟨areaIndex (0,5,8),true,(83027/250000)⟩, ⟨areaIndex (1,7,9),true,(91069/500000)⟩,
   ⟨areaIndex (1,4,7),true,(219933/1000000)⟩, ⟨areaIndex (1,2,7),true,(85289/500000)⟩, ⟨areaIndex (7,8,9),true,(63113/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 26,[13, 6, 496],⟨areaIndex (3,4,7),true,(323539/1000000)⟩⟩, .regular ⟨.polynomial 50,[497, 495, 12],⟨areaIndex (4,7,9),true,(156113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[493, 500, 9, 5, 493],⟨areaIndex (0,5,8),false,(461183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[494, 501, 10, 6, 532, 26],⟨areaIndex (2,3,8),true,(300757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[495, 502, 11, 7, 28, 505],⟨areaIndex (3,4,8),true,(21933/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(21933/200000)⟩, ⟨areaIndex (2,3,8),true,(300757/1000000)⟩, ⟨areaIndex (0,5,8),false,(461183/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(156113/500000)⟩, ⟨areaIndex (3,4,7),true,(323539/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(355951/500000)⟩,
   ⟨areaIndex (0,3,5),true,(375473/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(162977/500000)⟩,
   ⟨areaIndex (0,5,8),false,(461183/1000000)⟩, ⟨areaIndex (1,2,4),true,(483511/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(359643/1000000)⟩, ⟨areaIndex (1,3,9),true,(14929/125000)⟩, ⟨areaIndex (1,4,7),true,(219933/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(17849/25000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(180159/250000)⟩,
   ⟨areaIndex (2,3,8),true,(300757/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(81611/250000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(323539/1000000)⟩, ⟨areaIndex (3,4,8),true,(21933/200000)⟩,
   ⟨areaIndex (4,7,9),true,(156113/500000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmppStage1
