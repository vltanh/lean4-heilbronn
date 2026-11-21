module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmHLp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(99329/500000)), ((21139/200000),(361109/1000000)), ((626163/1000000),(880807/1000000)), ((47861/62500),(900019/1000000)), ((25139/62500),(133741/200000)), ((184241/200000),(1)), ((21133/200000),(15667/40000)), ((99503/250000),(193613/250000)), ((788513/1000000),(432527/500000)), ((430683/1000000),(33011/50000)), ((330837/1000000),(302563/500000)), ((428989/1000000),(190739/250000)), ((398111/500000),(1)), ((119863/1000000),(226617/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,8,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,8) false, Bracket.fact (1,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(245412860619/500000000000)⟩, ⟨areaIndex (3,7,9),false,(41248212993/250000000000)⟩, ⟨areaIndex (3,5,9),false,(400264964109/500000000000)⟩,
   ⟨areaIndex (3,4,9),false,(243366230637/500000000000)⟩, ⟨areaIndex (2,3,5),false,(937395597097/1000000000000)⟩, ⟨areaIndex (1,5,7),false,(8291409529/10000000000)⟩,
   ⟨areaIndex (1,4,5),false,(133741/200000)⟩, ⟨areaIndex (1,3,9),false,(34884870579/50000000000)⟩, ⟨areaIndex (1,3,5),false,(197886501641/200000000000)⟩,
   ⟨areaIndex (1,3,4),false,(41701888031/62500000000)⟩, ⟨areaIndex (1,2,5),false,(96889/125000)⟩, ⟨areaIndex (1,2,4),false,(96889/125000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,7,9),false,(540357/1000000)⟩, ⟨areaIndex (0,5,7),false,(380683016199/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(195039/250000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(816421678327/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(317825391933/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(25139/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(784302048797/1000000000000)⟩, ⟨areaIndex (1,5,9),true,(6939248113/15625000000)⟩, ⟨areaIndex (1,5,7),true,(549250209267/1000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(75771799489/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(865078189239/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(90512188919/250000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(287653908717/500000000000)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(619349806829/1000000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(18164109033/62500000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(722547/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(66467678499/200000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(452432197161/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(524309821819/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(47718778793/500000000000)⟩, ⟨areaIndex (0,1,7),true,(127365653619/1000000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(37626554907/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (245412860619/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (41248212993/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (400264964109/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (243366230637/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (937395597097/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (8291409529/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (133741/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (34884870579/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197886501641/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (41701888031/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (96889/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (96889/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (540357/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (380683016199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (195039/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (816421678327/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (317825391933/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (25139/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (784302048797/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (6939248113/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (549250209267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (75771799489/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (865078189239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (90512188919/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (287653908717/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (619349806829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (18164109033/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (722547/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (66467678499/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (452432197161/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (524309821819/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (47718778793/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (127365653619/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37626554907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 6 1 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 3 0 5 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 2 4 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 9 0 3 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 1 2 3 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,5,8) 6

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (1,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,4,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (5,7,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 2 3 5 7 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 9 1 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((-1),[(0,5,8),(0,1,5)]), ((1023/1000),[(0,5,8)]), ((-1023/1000),[(1,5,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .six 5 8 0 1 3 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,5,7)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,8,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 0 6 1 2 3 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (3,5,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 25, 21],⟨areaIndex (3,5,7),false,(42853/100000)⟩⟩, .regular ⟨.polynomial 1,[57, 35, 56, 37, 18],⟨areaIndex (2,5,9),true,(70439/500000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 37, 43, 38, 1],⟨areaIndex (1,2,3),true,(7159/20000)⟩⟩, .regular ⟨.polynomial 2,[45, 38, 44, 39, 15],⟨areaIndex (3,5,7),true,(110513/500000)⟩⟩,
   .regular ⟨.polynomial 3,[44, 36, 43, 37, 15],⟨areaIndex (4,5,8),true,(23429/250000)⟩⟩, .regular ⟨.polynomial 4,[58, 27, 51, 1, 19],⟨areaIndex (3,5,8),true,(42313/250000)⟩⟩,
   .regular ⟨.polynomial 5,[48, 26, 43, 0, 8],⟨areaIndex (1,5,8),true,(38879/200000)⟩⟩, .regular ⟨.polynomial 6,[43, 27, 5, 1, 9],⟨areaIndex (2,5,8),true,(120899/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 28, 35, 30, 8],⟨areaIndex (3,5,8),true,(2709/15625)⟩⟩, .regular ⟨.polynomial 8,[68, 5, 56, 50, 14],⟨areaIndex (0,3,7),true,(55897/500000)⟩⟩,
   .regular ⟨.polynomial 9,[45, 29, 40, 36, 11],⟨areaIndex (2,7,8),true,(2621/25000)⟩⟩, .regular ⟨.polynomial 10,[66, 35, 60, 41, 24],⟨areaIndex (2,4,9),true,(122601/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(122601/1000000)⟩, ⟨areaIndex (2,7,8),true,(2621/25000)⟩, ⟨areaIndex (0,3,7),true,(55897/500000)⟩,
   ⟨areaIndex (3,5,8),true,(2709/15625)⟩, ⟨areaIndex (2,5,8),true,(120899/1000000)⟩, ⟨areaIndex (1,5,8),true,(38879/200000)⟩,
   ⟨areaIndex (3,5,8),true,(42313/250000)⟩, ⟨areaIndex (4,5,8),true,(23429/250000)⟩, ⟨areaIndex (3,5,7),true,(110513/500000)⟩,
   ⟨areaIndex (1,2,3),true,(7159/20000)⟩, ⟨areaIndex (2,5,9),true,(70439/500000)⟩, ⟨areaIndex (3,5,7),false,(42853/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[56, 39, 49, 46, 19],⟨areaIndex (2,5,9),true,(30341/200000)⟩⟩, .regular ⟨.polynomial 12,[56, 61, 42, 73, 55, 63, 19],⟨areaIndex (0,3,6),true,(45899/250000)⟩⟩,
   .regular ⟨.polynomial 13,[61, 48, 35, 71, 59, 49, 18],⟨areaIndex (0,7,9),true,(281981/1000000)⟩⟩, .regular ⟨.polynomial 14,[39, 51, 45, 44, 3, 11, 17],⟨areaIndex (2,4,7),true,(16971/125000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 36, 42, 61, 68, 37, 18],⟨areaIndex (0,7,8),true,(56117/500000)⟩⟩, .regular ⟨.polynomial 16,[14, 38, 52, 54, 58, 4, 19],⟨areaIndex (1,2,7),true,(19397/100000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 59, 53],⟨areaIndex (1,2,3),true,(37997/100000)⟩⟩, .regular ⟨.polynomial 18,[54, 3, 47],⟨areaIndex (2,3,4),true,(40221/125000)⟩⟩,
   .regular ⟨.polynomial 19,[55, 9, 46],⟨areaIndex (2,3,8),true,(7271/25000)⟩⟩, .regular ⟨.polynomial 20,[13, 10, 43],⟨areaIndex (2,5,7),true,(318739/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (1,2,5),true,(37997/100000)⟩⟩, .regular ⟨.polynomial 22,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(37997/100000)⟩, ⟨areaIndex (2,5,7),true,(318739/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(7271/25000)⟩, ⟨areaIndex (2,3,4),true,(40221/125000)⟩, ⟨areaIndex (1,2,3),true,(37997/100000)⟩,
   ⟨areaIndex (1,2,7),true,(19397/100000)⟩, ⟨areaIndex (0,7,8),true,(56117/500000)⟩, ⟨areaIndex (2,4,7),true,(16971/125000)⟩,
   ⟨areaIndex (0,7,9),true,(281981/1000000)⟩, ⟨areaIndex (0,3,6),true,(45899/250000)⟩, ⟨areaIndex (2,5,9),true,(30341/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(84779/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[41, 16, 71, 77, 87, 67],⟨areaIndex (1,3,8),true,(32117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[42, 17, 72, 78, 85, 67, 64],⟨areaIndex (1,7,8),true,(147979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[42, 52, 12, 17, 90, 8, 71],⟨areaIndex (1,2,7),true,(98361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[42, 50, 11, 74, 82, 57, 56],⟨areaIndex (3,4,8),true,(61117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[41, 64, 70, 1, 39, 37],⟨areaIndex (1,5,7),false,(828123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[42, 65, 71, 2, 70, 63, 59],⟨areaIndex (4,5,7),true,(21593/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[40, 2, 70, 5, 91, 17, 81],⟨areaIndex (0,6,8),true,(105627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[2, 54, 5, 25, 76, 19, 62],⟨areaIndex (2,8,9),true,(10349/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[9, 29, 11, 68, 67, 60],⟨areaIndex (3,7,9),true,(46911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 29, 26, 66, 64, 58, 55],⟨areaIndex (7,8,9),true,(14813/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[38, 59, 1, 63, 14, 67, 2],⟨areaIndex (2,7,8),true,(26561/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(26561/200000)⟩, ⟨areaIndex (7,8,9),true,(14813/125000)⟩, ⟨areaIndex (3,7,9),true,(46911/500000)⟩,
   ⟨areaIndex (2,8,9),true,(10349/100000)⟩, ⟨areaIndex (0,6,8),true,(105627/1000000)⟩, ⟨areaIndex (4,5,7),true,(21593/125000)⟩,
   ⟨areaIndex (1,5,7),false,(828123/1000000)⟩, ⟨areaIndex (3,4,8),true,(61117/500000)⟩, ⟨areaIndex (1,2,7),true,(98361/500000)⟩,
   ⟨areaIndex (1,7,8),true,(147979/1000000)⟩, ⟨areaIndex (1,3,8),true,(32117/250000)⟩, ⟨areaIndex (2,4,5),false,(84779/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[38, 57, 2, 32, 17, 13, 80],⟨areaIndex (1,2,7),true,(226647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[39, 58, 3, 33, 39],⟨areaIndex (5,7,9),false,(242841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[0, 3, 58, 60, 34, 65],⟨areaIndex (3,5,8),true,(43803/250000)⟩⟩, .regular ⟨.polynomial 24,[87, 7, 62],⟨areaIndex (0,5,8),true,(291627/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 81, 75],⟨areaIndex (1,2,3),true,(412647/1000000)⟩⟩, .regular ⟨.polynomial 26,[76, 5, 67],⟨areaIndex (2,3,8),true,(63761/200000)⟩⟩,
   .regular ⟨.polynomial 27,[70, 8, 66],⟨areaIndex (3,4,9),true,(139911/500000)⟩⟩, .regular ⟨.polynomial 28,[65, 63, 8],⟨areaIndex (5,7,9),true,(38063/125000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 78, 88, 80, 56],⟨areaIndex (2,5,9),true,(156019/1000000)⟩⟩, .regular ⟨.polynomial 30,[96, 67, 5, 14, 59],⟨areaIndex (4,5,8),true,(20333/200000)⟩⟩,
   .regular ⟨.polynomial 6,[82, 66, 1, 7, 48],⟨areaIndex (2,5,8),true,(62631/500000)⟩⟩, .regular ⟨.polynomial 31,[43, 91, 3, 6, 13, 24, 49],⟨areaIndex (1,2,7),true,(227171/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(227171/1000000)⟩, ⟨areaIndex (2,5,8),true,(62631/500000)⟩, ⟨areaIndex (4,5,8),true,(20333/200000)⟩,
   ⟨areaIndex (2,5,9),true,(156019/1000000)⟩, ⟨areaIndex (5,7,9),true,(38063/125000)⟩, ⟨areaIndex (3,4,9),true,(139911/500000)⟩,
   ⟨areaIndex (2,3,8),true,(63761/200000)⟩, ⟨areaIndex (1,2,3),true,(412647/1000000)⟩, ⟨areaIndex (0,5,8),true,(291627/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(43803/250000)⟩, ⟨areaIndex (5,7,9),false,(242841/500000)⟩, ⟨areaIndex (1,2,7),true,(226647/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[7, 4, 90, 78, 25, 14, 24],⟨areaIndex (1,7,9),true,(133271/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 90, 84],⟨areaIndex (1,2,3),true,(413171/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[91, 1, 16],⟨areaIndex (1,3,9),true,(113341/250000)⟩⟩, .regular ⟨.polynomial 20,[4, 15, 73],⟨areaIndex (2,5,7),true,(351067/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[54, 18, 8],⟨areaIndex (3,5,7),false,(100551/250000)⟩⟩, .support 35 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [13, 71] ⟨areaIndex (1,5,8),true,(3141/15625)⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(413171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[71, 16, 15, 107, 114, 96, 93],⟨areaIndex (1,7,8),true,(148051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[26, 78, 0, 2, 100, 11, 86],⟨areaIndex (2,8,9),true,(52133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[33, 53, 5, 92, 12, 59],⟨areaIndex (5,7,9),false,(485347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[33, 12, 11, 90, 88, 82, 14],⟨areaIndex (7,8,9),true,(122001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[62, 83, 25, 87, 17, 91, 2],⟨areaIndex (2,7,8),true,(138297/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(138297/1000000)⟩, ⟨areaIndex (7,8,9),true,(122001/1000000)⟩, ⟨areaIndex (5,7,9),false,(485347/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(52133/500000)⟩, ⟨areaIndex (1,7,8),true,(148051/1000000)⟩, ⟨areaIndex (1,2,5),true,(413171/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(3141/15625)⟩, ⟨areaIndex (3,5,7),false,(100551/250000)⟩, ⟨areaIndex (2,5,7),true,(351067/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(113341/250000)⟩, ⟨areaIndex (1,2,3),true,(413171/1000000)⟩, ⟨areaIndex (1,7,9),true,(133271/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[62, 16, 26, 56, 122, 121, 118],⟨areaIndex (0,1,7),true,(129859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[63, 17, 27, 57, 11, 6, 105],⟨areaIndex (1,2,7),true,(25231/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[4, 3, 82, 84, 58, 89],⟨areaIndex (3,5,8),true,(175333/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 104, 98],⟨areaIndex (1,2,3),true,(43831/100000)⟩⟩,
   .regular ⟨.polynomial 26,[99, 4, 90],⟨areaIndex (2,3,8),true,(324297/1000000)⟩⟩, .regular ⟨.polynomial 28,[87, 85, 6],⟨areaIndex (5,7,9),true,(308001/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 100, 110, 102, 78],⟨areaIndex (2,5,9),true,(40117/250000)⟩⟩, .regular ⟨.polynomial 6,[103, 87, 0, 4, 69],⟨areaIndex (2,5,8),true,(6313/50000)⟩⟩,
   .regular ⟨.polynomial 36,[130, 88, 17, 28, 126, 5, 83],⟨areaIndex (1,5,8),true,(42669/200000)⟩⟩, .regular ⟨.polynomial 32,[5, 3, 111, 99, 14, 35, 45],⟨areaIndex (1,7,9),true,(280283/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[112, 111, 17],⟨areaIndex (1,5,7),true,(277937/500000)⟩⟩, .regular ⟨.polynomial 33,[112, 1, 37],⟨areaIndex (1,3,9),true,(93421/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(93421/200000)⟩, ⟨areaIndex (1,5,7),true,(277937/500000)⟩, ⟨areaIndex (1,7,9),true,(280283/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(42669/200000)⟩, ⟨areaIndex (2,5,8),true,(6313/50000)⟩, ⟨areaIndex (2,5,9),true,(40117/250000)⟩,
   ⟨areaIndex (5,7,9),true,(308001/1000000)⟩, ⟨areaIndex (2,3,8),true,(324297/1000000)⟩, ⟨areaIndex (1,2,3),true,(43831/100000)⟩,
   ⟨areaIndex (3,5,8),true,(175333/1000000)⟩, ⟨areaIndex (1,2,7),true,(25231/100000)⟩, ⟨areaIndex (0,1,7),true,(129859/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[4, 12, 94],⟨areaIndex (2,5,7),true,(357557/1000000)⟩⟩, .regular ⟨.polynomial 34,[75, 39, 7],⟨areaIndex (3,5,7),false,(398707/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10],⟨areaIndex (1,2,5),true,(43831/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[91, 12, 35, 127, 14, 116, 4],⟨areaIndex (1,7,8),true,(37313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[46, 98, 0, 7, 120, 9, 106],⟨areaIndex (2,8,9),true,(105159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[53, 73, 4, 112, 140, 139, 138],⟨areaIndex (0,1,7),true,(130503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[54, 74, 5, 113, 11, 80],⟨areaIndex (5,7,9),false,(484263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[54, 33, 11, 111, 109, 103, 13],⟨areaIndex (7,8,9),true,(122481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[83, 104, 46, 108, 15, 112, 3],⟨areaIndex (2,7,8),true,(139517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[83, 15, 47, 77, 17, 6, 125],⟨areaIndex (1,2,7),true,(266327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 102, 104, 78, 109],⟨areaIndex (3,5,8),true,(7029/40000)⟩⟩, .regular ⟨.polynomial 25,[1, 124, 118],⟨areaIndex (1,2,3),true,(452327/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(452327/1000000)⟩, ⟨areaIndex (3,5,8),true,(7029/40000)⟩, ⟨areaIndex (1,2,7),true,(266327/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(139517/1000000)⟩, ⟨areaIndex (7,8,9),true,(122481/1000000)⟩, ⟨areaIndex (5,7,9),false,(484263/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(130503/1000000)⟩, ⟨areaIndex (2,8,9),true,(105159/1000000)⟩, ⟨areaIndex (1,7,8),true,(37313/250000)⟩,
   ⟨areaIndex (1,2,5),true,(43831/100000)⟩, ⟨areaIndex (3,5,7),false,(398707/1000000)⟩, ⟨areaIndex (2,5,7),true,(357557/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[119, 3, 110],⟨areaIndex (2,3,8),true,(325517/1000000)⟩⟩, .regular ⟨.polynomial 38,[111, 51, 5],⟨areaIndex (3,8,9),true,(309303/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[108, 106, 6],⟨areaIndex (5,7,9),true,(308481/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 121, 131, 123, 99],⟨areaIndex (2,5,9),true,(163837/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[124, 108, 0, 5, 90],⟨areaIndex (2,5,8),true,(63539/500000)⟩⟩, .regular ⟨.polynomial 36,[151, 109, 17, 49, 147, 6, 104],⟨areaIndex (1,5,8),true,(21853/100000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 3, 132, 120, 15, 56, 66],⟨areaIndex (1,7,9),true,(143941/500000)⟩⟩, .regular ⟨.polynomial 37,[133, 132, 17],⟨areaIndex (1,5,7),true,(559371/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[133, 1, 58],⟨areaIndex (1,3,9),true,(29669/62500)⟩⟩, .regular ⟨.polynomial 20,[4, 12, 115],⟨areaIndex (2,5,7),true,(71919/200000)⟩⟩,
   .regular ⟨.polynomial 34,[96, 60, 7],⟨areaIndex (3,5,7),false,(398227/1000000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (1,2,5),true,(452327/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(452327/1000000)⟩, ⟨areaIndex (3,5,7),false,(398227/1000000)⟩, ⟨areaIndex (2,5,7),true,(71919/200000)⟩,
   ⟨areaIndex (1,3,9),true,(29669/62500)⟩, ⟨areaIndex (1,5,7),true,(559371/1000000)⟩, ⟨areaIndex (1,7,9),true,(143941/500000)⟩,
   ⟨areaIndex (1,5,8),true,(21853/100000)⟩, ⟨areaIndex (2,5,8),true,(63539/500000)⟩, ⟨areaIndex (2,5,9),true,(163837/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(308481/1000000)⟩, ⟨areaIndex (3,8,9),true,(309303/1000000)⟩, ⟨areaIndex (2,3,8),true,(325517/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[112, 13, 56, 148, 18, 137, 4],⟨areaIndex (1,7,8),true,(74883/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[67, 119, 0, 7, 141, 9, 127],⟨areaIndex (2,8,9),true,(10581/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[74, 94, 4, 133, 161, 160, 159],⟨areaIndex (0,1,7),true,(32679/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[75, 95, 5, 134, 11, 101],⟨areaIndex (5,7,9),false,(241721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[75, 54, 11, 132, 130, 124, 13],⟨areaIndex (7,8,9),true,(122547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[104, 125, 67, 129, 16, 133, 3],⟨areaIndex (2,7,8),true,(69937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[104, 15, 68, 98, 18, 6, 146],⟨areaIndex (1,2,7),true,(136789/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[105, 123, 17, 20, 19, 7, 147],⟨areaIndex (1,2,8),true,(136789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[4, 3, 124, 126, 100, 131],⟨areaIndex (3,5,8),true,(22003/125000)⟩⟩, .regular ⟨.polynomial 25,[2, 146, 140],⟨areaIndex (1,2,3),true,(229789/500000)⟩⟩,
   .regular ⟨.polynomial 26,[141, 4, 132],⟨areaIndex (2,3,8),true,(162937/500000)⟩⟩, .regular ⟨.polynomial 28,[129, 127, 6],⟨areaIndex (5,7,9),true,(308547/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(308547/1000000)⟩, ⟨areaIndex (2,3,8),true,(162937/500000)⟩, ⟨areaIndex (1,2,3),true,(229789/500000)⟩,
   ⟨areaIndex (3,5,8),true,(22003/125000)⟩, ⟨areaIndex (1,2,8),true,(136789/500000)⟩, ⟨areaIndex (1,2,7),true,(136789/500000)⟩,
   ⟨areaIndex (2,7,8),true,(69937/500000)⟩, ⟨areaIndex (7,8,9),true,(122547/1000000)⟩, ⟨areaIndex (5,7,9),false,(241721/500000)⟩,
   ⟨areaIndex (0,1,7),true,(32679/250000)⟩, ⟨areaIndex (2,8,9),true,(10581/100000)⟩, ⟨areaIndex (1,7,8),true,(74883/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[12, 142, 152, 144, 120],⟨areaIndex (2,5,9),true,(33143/200000)⟩⟩, .regular ⟨.polynomial 6,[145, 129, 0, 4, 111],⟨areaIndex (2,5,8),true,(1993/15625)⟩⟩,
   .regular ⟨.polynomial 39,[4, 158, 146, 170, 14, 96, 118],⟨areaIndex (0,2,6),true,(12553/62500)⟩⟩, .regular ⟨.polynomial 36,[173, 131, 18, 71, 169, 6, 126],⟨areaIndex (1,5,8),true,(221407/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 4, 154, 142, 16, 78, 88],⟨areaIndex (1,7,9),true,(36479/125000)⟩⟩, .regular ⟨.polynomial 37,[155, 154, 18],⟨areaIndex (1,5,7),true,(559851/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[155, 1, 80],⟨areaIndex (1,3,9),true,(239327/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 13, 137],⟨areaIndex (2,5,7),true,(180213/500000)⟩⟩,
   .regular ⟨.polynomial 34,[118, 82, 8],⟨areaIndex (3,5,7),false,(398161/1000000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (1,2,5),true,(229789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[134, 13, 78, 170, 19, 159, 4],⟨areaIndex (1,7,8),true,(149873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[130, 151, 158, 15, 179, 8, 169],⟨areaIndex (0,6,8),true,(105939/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(105939/1000000)⟩, ⟨areaIndex (1,7,8),true,(149873/1000000)⟩, ⟨areaIndex (1,2,5),true,(229789/500000)⟩,
   ⟨areaIndex (3,5,7),false,(398161/1000000)⟩, ⟨areaIndex (2,5,7),true,(180213/500000)⟩, ⟨areaIndex (1,3,9),true,(239327/500000)⟩,
   ⟨areaIndex (1,5,7),true,(559851/1000000)⟩, ⟨areaIndex (1,7,9),true,(36479/125000)⟩, ⟨areaIndex (1,5,8),true,(221407/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(12553/62500)⟩, ⟨areaIndex (2,5,8),true,(1993/15625)⟩, ⟨areaIndex (2,5,9),true,(33143/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[90, 142, 1, 8, 164, 11, 150],⟨areaIndex (2,8,9),true,(106159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[97, 117, 5, 156, 184, 183, 182],⟨areaIndex (0,1,7),true,(32701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[98, 118, 6, 157, 13, 124],⟨areaIndex (5,7,9),false,(60373/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[98, 77, 13, 155, 153, 147, 15],⟨areaIndex (7,8,9),true,(30639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[127, 148, 90, 152, 17, 156, 3],⟨areaIndex (2,7,8),true,(140009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[127, 17, 91, 121, 19, 7, 169],⟨areaIndex (1,2,7),true,(69313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 146, 148, 122, 153],⟨areaIndex (3,5,8),true,(17619/100000)⟩⟩, .regular ⟨.polynomial 24,[175, 7, 150],⟨areaIndex (0,5,8),true,(291939/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 169, 163],⟨areaIndex (1,2,3),true,(115813/250000)⟩⟩, .regular ⟨.polynomial 26,[164, 4, 155],⟨areaIndex (2,3,8),true,(326009/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[152, 150, 6],⟨areaIndex (5,7,9),true,(77139/250000)⟩⟩, .regular ⟨.polynomial 29,[13, 165, 175, 167, 143],⟨areaIndex (2,5,9),true,(166687/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(166687/1000000)⟩, ⟨areaIndex (5,7,9),true,(77139/250000)⟩, ⟨areaIndex (2,3,8),true,(326009/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(115813/250000)⟩, ⟨areaIndex (0,5,8),true,(291939/1000000)⟩, ⟨areaIndex (3,5,8),true,(17619/100000)⟩,
   ⟨areaIndex (1,2,7),true,(69313/250000)⟩, ⟨areaIndex (2,7,8),true,(140009/1000000)⟩, ⟨areaIndex (7,8,9),true,(30639/250000)⟩,
   ⟨areaIndex (5,7,9),false,(60373/125000)⟩, ⟨areaIndex (0,1,7),true,(32701/250000)⟩, ⟨areaIndex (2,8,9),true,(106159/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[183, 154, 4, 101, 146],⟨areaIndex (4,5,8),true,(12717/125000)⟩⟩, .regular ⟨.polynomial 6,[169, 153, 1, 6, 135],⟨areaIndex (2,5,8),true,(127801/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[196, 154, 19, 6, 192, 7, 149],⟨areaIndex (1,5,8),true,(44619/200000)⟩⟩, .regular ⟨.polynomial 37,[177, 176, 18],⟨areaIndex (1,5,7),true,(559917/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 11, 158],⟨areaIndex (2,5,7),true,(36081/100000)⟩⟩, .regular ⟨.polynomial 21,[8],⟨areaIndex (1,2,5),true,(115813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[154, 11, 10, 190, 16, 179, 2],⟨areaIndex (1,7,8),true,(9369/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[109, 161, 0, 4, 183, 7, 169],⟨areaIndex (2,8,9),true,(53169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[116, 136, 3, 175, 8, 142],⟨areaIndex (5,7,9),false,(482747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[116, 8, 7, 173, 171, 165, 10],⟨areaIndex (7,8,9),true,(122557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[145, 166, 108, 170, 12, 174, 2],⟨areaIndex (2,7,8),true,(140069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[145, 12, 109, 139, 14, 5, 187],⟨areaIndex (1,2,7),true,(279103/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(279103/1000000)⟩, ⟨areaIndex (2,7,8),true,(140069/1000000)⟩, ⟨areaIndex (7,8,9),true,(122557/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(482747/1000000)⟩, ⟨areaIndex (2,8,9),true,(53169/500000)⟩, ⟨areaIndex (1,7,8),true,(9369/62500)⟩,
   ⟨areaIndex (1,2,5),true,(115813/250000)⟩, ⟨areaIndex (2,5,7),true,(36081/100000)⟩, ⟨areaIndex (1,5,7),true,(559917/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(44619/200000)⟩, ⟨areaIndex (2,5,8),true,(127801/1000000)⟩, ⟨areaIndex (4,5,8),true,(12717/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 164, 166, 140, 171],⟨areaIndex (3,5,8),true,(176277/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 186, 180],⟨areaIndex (1,2,3),true,(465103/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[172, 112, 4],⟨areaIndex (3,8,9),true,(309379/1000000)⟩⟩, .regular ⟨.polynomial 28,[169, 167, 5],⟨areaIndex (5,7,9),true,(308557/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 182, 192, 184, 160],⟨areaIndex (2,5,9),true,(167179/1000000)⟩⟩, .regular ⟨.polynomial 6,[185, 169, 0, 4, 151],⟨areaIndex (2,5,8),true,(127927/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 7, 172],⟨areaIndex (2,5,7),true,(90249/250000)⟩⟩, .regular ⟨.polynomial 40,[153, 4, 171],⟨areaIndex (3,5,8),false,(398151/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(465103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[129, 149, 2, 188, 4, 155],⟨areaIndex (5,7,9),false,(482627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[156, 6, 120, 150, 8, 1, 198],⟨areaIndex (1,2,7),true,(140017/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[1, 13, 175, 177, 151, 182],⟨areaIndex (3,5,8),true,(176321/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(176321/1000000)⟩, ⟨areaIndex (1,2,7),true,(140017/500000)⟩, ⟨areaIndex (5,7,9),false,(482627/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(465103/1000000)⟩, ⟨areaIndex (3,5,8),false,(398151/1000000)⟩, ⟨areaIndex (2,5,7),true,(90249/250000)⟩,
   ⟨areaIndex (2,5,8),true,(127927/1000000)⟩, ⟨areaIndex (2,5,9),true,(167179/1000000)⟩, ⟨areaIndex (5,7,9),true,(308557/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(309379/1000000)⟩, ⟨areaIndex (1,2,3),true,(465103/1000000)⟩, ⟨areaIndex (3,5,8),true,(176277/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[1, 197, 191],⟨areaIndex (1,2,3),true,(233017/500000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (1,2,5),true,(233017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[160, 10, 124, 154, 1, 0, 202],⟨areaIndex (1,2,7),true,(140251/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[161, 179, 12, 3, 2, 1, 203],⟨areaIndex (1,2,8),true,(140251/500000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 201, 195],⟨areaIndex (1,2,3),true,(233251/500000)⟩⟩, .regular ⟨.polynomial 39,[0, 209, 197, 221, 3, 147, 169],⟨areaIndex (0,2,6),true,(102021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[173, 194, 201, 2, 222, 0, 212],⟨areaIndex (0,6,8),true,(106323/1000000)⟩⟩, .regular ⟨.polynomial 24,[211, 0, 186],⟨areaIndex (0,5,8),true,(292323/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(292323/1000000)⟩, ⟨areaIndex (0,6,8),true,(106323/1000000)⟩, ⟨areaIndex (0,2,6),true,(102021/500000)⟩,
   ⟨areaIndex (1,2,3),true,(233251/500000)⟩, ⟨areaIndex (1,2,8),true,(140251/500000)⟩, ⟨areaIndex (1,2,7),true,(140251/500000)⟩,
   ⟨areaIndex (1,2,5),true,(233017/500000)⟩, ⟨areaIndex (1,2,3),true,(233017/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(292323/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(139911/500000)⟩, ⟨areaIndex (3,5,8),false,(398151/1000000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,8,9),true,(309379/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(308557/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlpStage1
