module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmmpmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(325763/500000)), ((21139/200000),(201211/500000)), ((292067/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((292067/500000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(46181/62500)), ((212863/1000000),(538199/1000000)), ((50217/200000),(365793/500000)), ((118481/250000),(220913/250000)), ((185407/250000),(1)), ((119863/1000000),(101141/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(81523198447/125000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(472837769/500000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(149033054367/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(71460394053/100000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(6883034777/62500000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(100966945633/250000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (81523198447/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (472837769/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (149033054367/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (71460394053/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (6883034777/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (100966945633/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 1 2 4 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 2 1 3 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 2 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 0 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 0 3 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 8 0 2 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 1 3 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 8 0 4 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 7 0 1 2 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 2 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,5,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,1,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,5,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 0 1 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 1 3 4 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 1 3 4 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 1 2 4

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,3,5,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 3 5 2 4 7 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,7,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def terms62 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   clause62_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 51, 31],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 52, 16],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 39, 19],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 53, 65, 59, 15],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 51, 60, 56, 12],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[69, 35, 63, 47, 11],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 33, 39, 38, 8],⟨areaIndex (2,4,9),true,(103187/1000000)⟩⟩, .regular ⟨.polynomial 7,[65, 44, 58, 53, 20],⟨areaIndex (2,4,8),true,(31657/250000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 27, 48, 36, 10],⟨areaIndex (1,5,8),true,(94817/500000)⟩⟩, .regular ⟨.polynomial 9,[41, 28, 37, 32, 11],⟨areaIndex (4,5,8),true,(95687/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 74, 38, 72, 2, 71, 11],⟨areaIndex (0,1,8),true,(447/4000)⟩⟩, .regular ⟨.polynomial 11,[52, 68, 32, 75, 48, 70, 23],⟨areaIndex (1,3,8),true,(25999/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(25999/250000)⟩, ⟨areaIndex (0,1,8),true,(447/4000)⟩, ⟨areaIndex (4,5,8),true,(95687/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(94817/500000)⟩, ⟨areaIndex (2,4,8),true,(31657/250000)⟩, ⟨areaIndex (2,4,9),true,(103187/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (1,5,8),false,(695577/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[28, 6, 38, 62, 4, 59, 10],⟨areaIndex (2,4,7),true,(24517/200000)⟩⟩, .regular ⟨.polynomial 13,[27, 76, 60, 53, 62, 52, 17],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 2, 40, 54, 42, 53, 21],⟨areaIndex (5,7,8),true,(132539/1000000)⟩⟩, .regular ⟨.polynomial 15,[70, 51, 35, 75, 65, 54, 24],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 53, 51, 5, 71, 59, 28],⟨areaIndex (1,3,8),true,(72957/500000)⟩⟩, .regular ⟨.polynomial 17,[57, 43, 36, 61, 0, 46, 14],⟨areaIndex (2,3,7),true,(56487/500000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 42, 65, 10, 68, 44, 17],⟨areaIndex (4,7,9),true,(73511/500000)⟩⟩, .regular ⟨.polynomial 19,[83, 41, 77, 58, 81, 1, 25],⟨areaIndex (0,3,7),true,(134957/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 68, 70, 46, 14, 36, 32],⟨areaIndex (7,8,9),true,(2939/31250)⟩⟩, .regular ⟨.polynomial 21,[56, 6, 44, 47, 55, 37, 22],⟨areaIndex (3,7,8),true,(50413/500000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 73, 59],⟨areaIndex (0,1,4),true,(1191/4000)⟩⟩, .regular ⟨.polynomial 23,[18, 71, 49],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,1,4),true,(1191/4000)⟩, ⟨areaIndex (3,7,8),true,(50413/500000)⟩,
   ⟨areaIndex (7,8,9),true,(2939/31250)⟩, ⟨areaIndex (0,3,7),true,(134957/1000000)⟩, ⟨areaIndex (4,7,9),true,(73511/500000)⟩,
   ⟨areaIndex (2,3,7),true,(56487/500000)⟩, ⟨areaIndex (1,3,8),true,(72957/500000)⟩, ⟨areaIndex (1,4,7),true,(125947/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(132539/1000000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (2,4,7),true,(24517/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4, 71, 42],⟨areaIndex (0,3,9),true,(320957/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 72, 39],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[70, 65, 8],⟨areaIndex (1,2,3),true,(149487/500000)⟩⟩, .regular ⟨.polynomial 27,[71, 11, 14],⟨areaIndex (1,2,4),true,(85383/250000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 64, 9],⟨areaIndex (1,4,9),true,(365969/1000000)⟩⟩, .regular ⟨.polynomial 29,[30, 16, 58],⟨areaIndex (4,5,7),false,(83249/125000)⟩⟩,
   .regular ⟨.polynomial 30,[59, 56, 15],⟨areaIndex (2,5,8),true,(318539/1000000)⟩⟩, .regular ⟨.polynomial 31,[50, 9, 16],⟨areaIndex (3,5,7),true,(65273/200000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 48, 17],⟨areaIndex (4,5,7),true,(160613/500000)⟩⟩, .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [7, 33] ⟨areaIndex (0,2,5),true,(23601/200000)⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (1,2,5),true,(149487/500000)⟩⟩, .regular ⟨.polynomial 35,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(149487/500000)⟩, ⟨areaIndex (0,2,5),true,(23601/200000)⟩,
   ⟨areaIndex (4,5,7),true,(160613/500000)⟩, ⟨areaIndex (3,5,7),true,(65273/200000)⟩, ⟨areaIndex (2,5,8),true,(318539/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(83249/125000)⟩, ⟨areaIndex (1,4,9),true,(365969/1000000)⟩, ⟨areaIndex (1,2,4),true,(85383/250000)⟩,
   ⟨areaIndex (1,2,3),true,(149487/500000)⟩, ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,3,9),true,(320957/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[49, 73, 87, 25, 100, 48],⟨areaIndex (0,2,8),false,(320007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[50, 74, 88, 26, 33, 45],⟨areaIndex (0,8,9),false,(318847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[51, 75, 89, 27, 96, 10],⟨areaIndex (2,4,8),true,(67383/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[52, 76, 90, 28, 5, 4, 40],⟨areaIndex (2,5,8),false,(597851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[53, 77, 91, 29, 15, 78, 60],⟨areaIndex (3,8,9),true,(146873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[54, 78, 92, 30, 91, 12],⟨areaIndex (4,8,9),true,(68973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[5, 68, 90, 37, 97, 77, 63],⟨areaIndex (3,4,7),true,(123721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 69, 91, 38, 18, 76, 2],⟨areaIndex (3,7,9),true,(67389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 70, 92, 39, 94, 37, 2],⟨areaIndex (4,7,9),true,(194621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[56, 66, 96, 98, 105, 84, 29],⟨areaIndex (1,7,8),true,(98139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[54, 1, 93, 98, 54],⟨areaIndex (0,4,7),false,(148129/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 26, 94, 95, 111, 90, 89],⟨areaIndex (1,2,7),true,(961/8000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(961/8000)⟩, ⟨areaIndex (0,4,7),false,(148129/250000)⟩, ⟨areaIndex (1,7,8),true,(98139/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(194621/1000000)⟩, ⟨areaIndex (3,7,9),true,(67389/500000)⟩, ⟨areaIndex (3,4,7),true,(123721/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(68973/500000)⟩, ⟨areaIndex (3,8,9),true,(146873/1000000)⟩, ⟨areaIndex (2,5,8),false,(597851/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(67383/500000)⟩, ⟨areaIndex (0,8,9),false,(318847/500000)⟩, ⟨areaIndex (0,2,8),false,(320007/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[55, 30, 87, 0, 25, 106, 103],⟨areaIndex (0,4,7),true,(5276/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[56, 31, 88, 1, 38, 25, 102],⟨areaIndex (0,7,8),true,(30573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[54, 6, 86, 89, 111, 104, 24],⟨areaIndex (0,5,7),true,(18537/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[55, 7, 87, 90, 88, 72, 9],⟨areaIndex (4,7,8),true,(98937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[55, 42, 43, 89, 25, 87, 86],⟨areaIndex (2,3,8),true,(198739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[56, 43, 44, 90, 92, 10, 21],⟨areaIndex (3,7,8),true,(62113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[18, 73, 23, 1, 20, 108],⟨areaIndex (0,5,8),true,(27521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[19, 74, 24, 2, 20, 95],⟨areaIndex (1,5,8),true,(15219/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[20, 75, 25, 3, 88, 79],⟨areaIndex (4,5,8),true,(103821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[58, 24, 86, 44, 121, 34, 118],⟨areaIndex (0,1,7),true,(114599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[59, 1, 27, 19, 122, 35, 119],⟨areaIndex (0,1,8),true,(83491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 44, 85, 88, 93, 6],⟨areaIndex (2,3,7),true,(138871/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(138871/1000000)⟩, ⟨areaIndex (0,1,8),true,(83491/500000)⟩, ⟨areaIndex (0,1,7),true,(114599/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(103821/1000000)⟩, ⟨areaIndex (1,5,8),true,(15219/62500)⟩, ⟨areaIndex (0,5,8),true,(27521/250000)⟩,
   ⟨areaIndex (3,7,8),true,(62113/500000)⟩, ⟨areaIndex (2,3,8),true,(198739/1000000)⟩, ⟨areaIndex (4,7,8),true,(98937/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(18537/125000)⟩, ⟨areaIndex (0,7,8),true,(30573/250000)⟩, ⟨areaIndex (0,4,7),true,(5276/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[20, 45, 86, 89, 92, 21],⟨areaIndex (2,4,7),true,(3223/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[31, 46, 9, 4, 96, 95, 1],⟨areaIndex (2,3,8),true,(41423/200000)⟩⟩,
   .regular ⟨.polynomial 36,[88, 10],⟨areaIndex (0,2,4),true,(698787/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 42],⟨areaIndex (0,4,9),true,(139967/200000)⟩⟩,
   .regular ⟨.polynomial 38,[90, 10],⟨areaIndex (2,3,5),true,(181019/250000)⟩⟩, .regular ⟨.polynomial 39,[91, 13],⟨areaIndex (2,4,5),true,(698787/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 117, 103],⟨areaIndex (0,1,4),true,(176491/500000)⟩⟩, .regular ⟨.polynomial 41,[120, 12, 86],⟨areaIndex (0,3,5),true,(74021/250000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 115, 82],⟨areaIndex (0,5,9),true,(41787/125000)⟩⟩, .regular ⟨.polynomial 43,[21, 53, 8],⟨areaIndex (1,2,4),true,(23437/62500)⟩⟩,
   .regular ⟨.polynomial 44,[22, 24, 96],⟨areaIndex (1,2,8),true,(9727/31250)⟩⟩, .regular ⟨.polynomial 45,[55, 107, 26],⟨areaIndex (1,4,9),true,(6462/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(6462/15625)⟩, ⟨areaIndex (1,2,8),true,(9727/31250)⟩, ⟨areaIndex (1,2,4),true,(23437/62500)⟩,
   ⟨areaIndex (0,5,9),true,(41787/125000)⟩, ⟨areaIndex (0,3,5),true,(74021/250000)⟩, ⟨areaIndex (0,1,4),true,(176491/500000)⟩,
   ⟨areaIndex (2,4,5),true,(698787/1000000)⟩, ⟨areaIndex (2,3,5),true,(181019/250000)⟩, ⟨areaIndex (0,4,9),true,(139967/200000)⟩,
   ⟨areaIndex (0,2,4),true,(698787/1000000)⟩, ⟨areaIndex (2,3,8),true,(41423/200000)⟩, ⟨areaIndex (2,4,7),true,(3223/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[91, 18, 57],⟨areaIndex (3,5,7),true,(69953/200000)⟩⟩, .regular ⟨.polynomial 47,[137, 128, 6, 132, 85],⟨areaIndex (0,1,3),true,(9557/50000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 121, 68, 25, 82],⟨areaIndex (0,2,7),true,(110027/1000000)⟩⟩, .regular ⟨.polynomial 5,[139, 68, 12, 117, 81],⟨areaIndex (0,2,9),true,(96127/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[111, 103, 109, 10, 40],⟨areaIndex (2,4,9),true,(54039/500000)⟩⟩, .regular ⟨.polynomial 48,[12, 103, 15, 106, 37],⟨areaIndex (2,3,7),true,(144853/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 115, 129, 8, 91],⟨areaIndex (2,4,8),true,(139743/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 99, 134, 7, 87],⟨areaIndex (1,3,4),true,(168397/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[131, 35, 16, 28, 33],⟨areaIndex (4,8,9),true,(36851/250000)⟩⟩, .regular ⟨.polynomial 51,[142, 16, 13, 46, 86],⟨areaIndex (0,2,5),true,(157407/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 101, 14, 51, 46],⟨areaIndex (0,5,8),true,(30031/250000)⟩⟩, .regular ⟨.polynomial 53,[48, 10, 123, 112, 47],⟨areaIndex (1,5,7),true,(35487/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(35487/200000)⟩, ⟨areaIndex (0,5,8),true,(30031/250000)⟩, ⟨areaIndex (0,2,5),true,(157407/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(36851/250000)⟩, ⟨areaIndex (1,3,4),true,(168397/1000000)⟩, ⟨areaIndex (2,4,8),true,(139743/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(144853/1000000)⟩, ⟨areaIndex (2,4,9),true,(54039/500000)⟩, ⟨areaIndex (0,2,9),true,(96127/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(110027/1000000)⟩, ⟨areaIndex (0,1,3),true,(9557/50000)⟩, ⟨areaIndex (3,5,7),true,(69953/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[18, 103, 53, 107, 48],⟨areaIndex (4,5,8),true,(13039/125000)⟩⟩, .regular ⟨.polynomial 12,[33, 9, 111, 21, 6, 132, 47],⟨areaIndex (2,4,7),true,(34339/250000)⟩⟩,
   .regular ⟨.polynomial 13,[100, 12, 133, 126, 17, 125, 90],⟨areaIndex (0,5,7),true,(29897/200000)⟩⟩, .regular ⟨.polynomial 14,[116, 70, 113, 127, 56, 126, 94],⟨areaIndex (5,7,8),true,(28691/200000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 57, 125, 6, 139, 53, 89],⟨areaIndex (0,1,8),true,(175687/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 118, 46, 54, 128, 23, 53],⟨areaIndex (1,4,7),true,(129699/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 59, 111, 55, 127, 25, 91],⟨areaIndex (1,3,8),true,(168771/1000000)⟩⟩, .regular ⟨.polynomial 19,[155, 48, 28, 130, 24, 13, 97],⟨areaIndex (0,3,7),true,(20561/125000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 42, 28, 118, 16, 40, 104],⟨areaIndex (7,8,9),true,(12451/125000)⟩⟩, .regular ⟨.polynomial 57,[157, 48, 23, 140, 26, 118, 105],⟨areaIndex (1,7,9),true,(97327/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 145, 131],⟨areaIndex (0,1,4),true,(361687/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 45, 121],⟨areaIndex (0,2,8),true,(325319/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(325319/1000000)⟩, ⟨areaIndex (0,1,4),true,(361687/1000000)⟩, ⟨areaIndex (1,7,9),true,(97327/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(12451/125000)⟩, ⟨areaIndex (0,3,7),true,(20561/125000)⟩, ⟨areaIndex (1,3,8),true,(168771/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(129699/1000000)⟩, ⟨areaIndex (0,1,8),true,(175687/1000000)⟩, ⟨areaIndex (5,7,8),true,(28691/200000)⟩,
   ⟨areaIndex (0,5,7),true,(29897/200000)⟩, ⟨areaIndex (2,4,7),true,(34339/250000)⟩, ⟨areaIndex (4,5,8),true,(13039/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[149, 13, 115],⟨areaIndex (0,3,5),true,(76531/250000)⟩⟩, .regular ⟨.polynomial 24,[5, 144, 53],⟨areaIndex (0,3,9),true,(196133/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 145, 112],⟨areaIndex (0,5,9),true,(67097/200000)⟩⟩, .regular ⟨.polynomial 26,[51, 138, 21],⟨areaIndex (1,2,3),true,(178989/500000)⟩⟩,
   .regular ⟨.polynomial 27,[52, 10, 14],⟨areaIndex (1,2,4),true,(19359/50000)⟩⟩, .regular ⟨.polynomial 59,[140, 7, 57],⟨areaIndex (1,3,9),true,(65021/200000)⟩⟩,
   .regular ⟨.polynomial 29,[103, 16, 131],⟨areaIndex (4,5,7),false,(651221/1000000)⟩⟩, .regular ⟨.polynomial 30,[132, 129, 15],⟨areaIndex (2,5,8),true,(65891/200000)⟩⟩,
   .regular ⟨.polynomial 31,[123, 50, 16],⟨areaIndex (3,5,7),true,(360681/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 53, 17],⟨areaIndex (4,5,7),true,(21669/62500)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(178989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[120, 144, 158, 18, 44, 6],⟨areaIndex (2,4,8),true,(141329/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(141329/1000000)⟩, ⟨areaIndex (1,2,5),true,(178989/500000)⟩, ⟨areaIndex (4,5,7),true,(21669/62500)⟩,
   ⟨areaIndex (3,5,7),true,(360681/1000000)⟩, ⟨areaIndex (2,5,8),true,(65891/200000)⟩, ⟨areaIndex (4,5,7),false,(651221/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(65021/200000)⟩, ⟨areaIndex (1,2,4),true,(19359/50000)⟩, ⟨areaIndex (1,2,3),true,(178989/500000)⟩,
   ⟨areaIndex (0,5,9),true,(67097/200000)⟩, ⟨areaIndex (0,3,9),true,(196133/500000)⟩, ⟨areaIndex (0,3,5),true,(76531/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[121, 145, 159, 19, 26, 1, 109],⟨areaIndex (2,5,8),false,(146261/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[122, 146, 160, 20, 11, 7, 129],⟨areaIndex (3,8,9),true,(162153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[122, 2, 161, 14, 34, 118],⟨areaIndex (0,8,9),false,(636051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[74, 137, 61, 36, 166, 146, 132],⟨areaIndex (3,4,7),true,(24977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[75, 138, 62, 37, 14, 145, 2],⟨areaIndex (3,7,9),true,(74187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[76, 139, 63, 38, 49, 36, 32],⟨areaIndex (4,7,9),true,(100413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[124, 133, 31, 167, 56, 153, 30],⟨areaIndex (1,7,8),true,(26051/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[68, 63, 65, 166, 51, 1],⟨areaIndex (4,8,9),true,(74189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[124, 2, 163, 67, 124],⟨areaIndex (0,4,7),false,(586311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 24, 164, 67, 181, 46, 159],⟨areaIndex (1,2,7),true,(124913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[125, 40, 157, 0, 23, 55, 173],⟨areaIndex (0,4,7),true,(5508/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[126, 41, 158, 1, 30, 23, 172],⟨areaIndex (0,7,8),true,(14139/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(14139/100000)⟩, ⟨areaIndex (0,4,7),true,(5508/15625)⟩, ⟨areaIndex (1,2,7),true,(124913/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(586311/1000000)⟩, ⟨areaIndex (4,8,9),true,(74189/500000)⟩, ⟨areaIndex (1,7,8),true,(26051/250000)⟩,
   ⟨areaIndex (4,7,9),true,(100413/500000)⟩, ⟨areaIndex (3,7,9),true,(74187/500000)⟩, ⟨areaIndex (3,4,7),true,(24977/200000)⟩,
   ⟨areaIndex (0,8,9),false,(636051/1000000)⟩, ⟨areaIndex (3,8,9),true,(162153/1000000)⟩, ⟨areaIndex (2,5,8),false,(146261/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[124, 7, 26, 159, 181, 23, 21],⟨areaIndex (0,5,7),true,(77251/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[125, 8, 27, 160, 158, 142, 5],⟨areaIndex (4,7,8),true,(25079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[125, 37, 66, 159, 22, 157, 57],⟨areaIndex (2,3,8),true,(10533/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[126, 38, 67, 160, 162, 11, 18],⟨areaIndex (3,7,8),true,(26009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[88, 143, 20, 1, 42, 27],⟨areaIndex (0,5,8),true,(25467/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[89, 144, 21, 2, 18, 165],⟨areaIndex (1,5,8),true,(16053/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[90, 145, 22, 3, 60, 149],⟨areaIndex (4,5,8),true,(105431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[128, 21, 156, 41, 191, 32, 188],⟨areaIndex (0,1,7),true,(1896/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[129, 22, 157, 42, 92, 151],⟨areaIndex (3,5,7),false,(660191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[130, 2, 25, 21, 193, 34, 190],⟨areaIndex (0,1,8),true,(193411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[21, 42, 156, 159, 65, 7],⟨areaIndex (2,3,7),true,(148587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[28, 43, 9, 4, 166, 66, 0],⟨areaIndex (2,3,8),true,(216603/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(216603/1000000)⟩, ⟨areaIndex (2,3,7),true,(148587/1000000)⟩, ⟨areaIndex (0,1,8),true,(193411/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(660191/1000000)⟩, ⟨areaIndex (0,1,7),true,(1896/15625)⟩, ⟨areaIndex (4,5,8),true,(105431/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(16053/62500)⟩, ⟨areaIndex (0,5,8),true,(25467/200000)⟩, ⟨areaIndex (3,7,8),true,(26009/200000)⟩,
   ⟨areaIndex (2,3,8),true,(10533/50000)⟩, ⟨areaIndex (4,7,8),true,(25079/250000)⟩, ⟨areaIndex (0,5,7),true,(77251/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[158, 10],⟨areaIndex (0,2,4),true,(350083/500000)⟩⟩, .regular ⟨.polynomial 37,[11, 40],⟨areaIndex (0,4,9),true,(353387/500000)⟩⟩,
   .regular ⟨.polynomial 38,[160, 10],⟨areaIndex (2,3,5),true,(145979/200000)⟩⟩, .regular ⟨.polynomial 39,[161, 13],⟨areaIndex (2,4,5),true,(350083/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 187, 173],⟨areaIndex (0,1,4),true,(379411/1000000)⟩⟩, .regular ⟨.polynomial 41,[190, 12, 156],⟨areaIndex (0,3,5),true,(62667/200000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 185, 152],⟨areaIndex (0,5,9),true,(170251/500000)⟩⟩, .regular ⟨.polynomial 43,[21, 49, 53],⟨areaIndex (1,2,4),true,(12249/31250)⟩⟩,
   .regular ⟨.polynomial 44,[22, 25, 166],⟨areaIndex (1,2,8),true,(322117/1000000)⟩⟩, .regular ⟨.polynomial 45,[51, 47, 27],⟨areaIndex (1,4,9),true,(106963/250000)⟩⟩,
   .regular ⟨.polynomial 46,[161, 18, 54],⟨areaIndex (3,5,7),true,(733/2000)⟩⟩, .regular ⟨.polynomial 4,[10, 190, 67, 24, 151],⟨areaIndex (0,2,7),true,(28121/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(28121/250000)⟩, ⟨areaIndex (3,5,7),true,(733/2000)⟩, ⟨areaIndex (1,4,9),true,(106963/250000)⟩,
   ⟨areaIndex (1,2,8),true,(322117/1000000)⟩, ⟨areaIndex (1,2,4),true,(12249/31250)⟩, ⟨areaIndex (0,5,9),true,(170251/500000)⟩,
   ⟨areaIndex (0,3,5),true,(62667/200000)⟩, ⟨areaIndex (0,1,4),true,(379411/1000000)⟩, ⟨areaIndex (2,4,5),true,(350083/500000)⟩,
   ⟨areaIndex (2,3,5),true,(145979/200000)⟩, ⟨areaIndex (0,4,9),true,(353387/500000)⟩, ⟨areaIndex (0,2,4),true,(350083/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 5,[208, 67, 11, 186, 150],⟨areaIndex (0,2,9),true,(96879/1000000)⟩⟩, .regular ⟨.polynomial 6,[180, 172, 178, 9, 109],⟨areaIndex (2,4,9),true,(108219/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 172, 14, 175, 37],⟨areaIndex (2,3,7),true,(150457/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 184, 198, 7, 160],⟨areaIndex (2,4,8),true,(35533/250000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 168, 203, 6, 156],⟨areaIndex (1,3,4),true,(87859/500000)⟩⟩, .regular ⟨.polynomial 50,[200, 35, 15, 27, 32],⟨areaIndex (4,8,9),true,(152781/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[211, 15, 12, 43, 155],⟨areaIndex (0,2,5),true,(90917/500000)⟩⟩, .regular ⟨.polynomial 52,[0, 170, 13, 47, 115],⟨areaIndex (0,5,8),true,(132459/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[45, 9, 192, 181, 116],⟨areaIndex (1,5,7),true,(103397/500000)⟩⟩, .regular ⟨.polynomial 9,[17, 172, 49, 176, 117],⟨areaIndex (4,5,8),true,(105573/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[32, 9, 180, 20, 6, 201, 43],⟨areaIndex (2,4,7),true,(139401/1000000)⟩⟩, .regular ⟨.polynomial 14,[184, 64, 181, 195, 51, 194, 162],⟨areaIndex (5,7,8),true,(7399/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(7399/50000)⟩, ⟨areaIndex (2,4,7),true,(139401/1000000)⟩, ⟨areaIndex (4,5,8),true,(105573/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(103397/500000)⟩, ⟨areaIndex (0,5,8),true,(132459/1000000)⟩, ⟨areaIndex (0,2,5),true,(90917/500000)⟩,
   ⟨areaIndex (4,8,9),true,(152781/1000000)⟩, ⟨areaIndex (1,3,4),true,(87859/500000)⟩, ⟨areaIndex (2,4,8),true,(35533/250000)⟩,
   ⟨areaIndex (2,3,7),true,(150457/1000000)⟩, ⟨areaIndex (2,4,9),true,(108219/1000000)⟩, ⟨areaIndex (0,2,9),true,(96879/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[19, 52, 193, 5, 207, 49, 157],⟨areaIndex (0,1,8),true,(12421/62500)⟩⟩, .regular ⟨.polynomial 55,[8, 186, 45, 50, 196, 21, 121],⟨areaIndex (1,4,7),true,(139099/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 54, 179, 51, 195, 23, 159],⟨areaIndex (1,3,8),true,(18043/100000)⟩⟩, .regular ⟨.polynomial 60,[4, 178, 37, 24, 185, 182, 30],⟨areaIndex (2,4,8),true,(28729/200000)⟩⟩,
   .regular ⟨.polynomial 19,[224, 48, 27, 199, 23, 13, 166],⟨areaIndex (0,3,7),true,(172467/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 41, 27, 187, 16, 39, 173],⟨areaIndex (7,8,9),true,(5147/50000)⟩⟩,
   .regular ⟨.polynomial 57,[226, 48, 22, 209, 25, 187, 174],⟨areaIndex (1,7,9),true,(641/6250)⟩⟩, .regular ⟨.polynomial 22,[6, 214, 200],⟨areaIndex (0,1,4),true,(12023/31250)⟩⟩,
   .regular ⟨.polynomial 23,[20, 44, 190],⟨areaIndex (0,2,8),true,(173437/500000)⟩⟩, .regular ⟨.polynomial 58,[218, 13, 184],⟨areaIndex (0,3,5),true,(318459/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 213, 53],⟨areaIndex (0,3,9),true,(413841/1000000)⟩⟩, .regular ⟨.polynomial 26,[49, 206, 20],⟨areaIndex (1,2,3),true,(36837/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(36837/100000)⟩, ⟨areaIndex (0,3,9),true,(413841/1000000)⟩, ⟨areaIndex (0,3,5),true,(318459/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(173437/500000)⟩, ⟨areaIndex (0,1,4),true,(12023/31250)⟩, ⟨areaIndex (1,7,9),true,(641/6250)⟩,
   ⟨areaIndex (7,8,9),true,(5147/50000)⟩, ⟨areaIndex (0,3,7),true,(172467/1000000)⟩, ⟨areaIndex (2,4,8),true,(28729/200000)⟩,
   ⟨areaIndex (1,3,8),true,(18043/100000)⟩, ⟨areaIndex (1,4,7),true,(139099/1000000)⟩, ⟨areaIndex (0,1,8),true,(12421/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 59,[207, 5, 55],⟨areaIndex (1,3,9),true,(171967/500000)⟩⟩, .regular ⟨.polynomial 29,[170, 14, 198],⟨areaIndex (4,5,7),false,(81147/125000)⟩⟩,
   .regular ⟨.polynomial 30,[199, 196, 14],⟨areaIndex (2,5,8),true,(16699/50000)⟩⟩, .regular ⟨.polynomial 31,[190, 47, 15],⟨areaIndex (3,5,7),true,(14841/40000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 50, 16],⟨areaIndex (4,5,7),true,(353869/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(36837/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[187, 211, 225, 17, 23, 0, 175],⟨areaIndex (2,5,8),false,(18141/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[188, 212, 226, 18, 8, 6, 195],⟨areaIndex (3,8,9),true,(167411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[188, 16, 227, 11, 31, 184],⟨areaIndex (0,8,9),false,(633659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[140, 203, 57, 33, 232, 212, 198],⟨areaIndex (3,4,7),true,(125643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[141, 204, 58, 34, 11, 211, 2],⟨areaIndex (3,7,9),true,(152699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[142, 205, 59, 35, 45, 33, 29],⟨areaIndex (4,7,9),true,(101513/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(101513/500000)⟩, ⟨areaIndex (3,7,9),true,(152699/1000000)⟩, ⟨areaIndex (3,4,7),true,(125643/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(633659/1000000)⟩, ⟨areaIndex (3,8,9),true,(167411/1000000)⟩, ⟨areaIndex (2,5,8),false,(18141/31250)⟩,
   ⟨areaIndex (1,2,5),true,(36837/100000)⟩, ⟨areaIndex (4,5,7),true,(353869/1000000)⟩, ⟨areaIndex (3,5,7),true,(14841/40000)⟩,
   ⟨areaIndex (2,5,8),true,(16699/50000)⟩, ⟨areaIndex (4,5,7),false,(81147/125000)⟩, ⟨areaIndex (1,3,9),true,(171967/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[190, 199, 28, 233, 52, 219, 27],⟨areaIndex (1,7,8),true,(108019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[64, 59, 61, 232, 47, 1],⟨areaIndex (4,8,9),true,(15313/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[190, 2, 229, 63, 190],⟨areaIndex (0,4,7),false,(584111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 21, 230, 63, 247, 42, 225],⟨areaIndex (1,2,7),true,(63313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[191, 37, 223, 0, 27, 19, 237],⟨areaIndex (0,7,8),true,(149943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[189, 6, 22, 224, 21, 240, 51],⟨areaIndex (0,4,7),true,(7169/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[190, 7, 23, 225, 247, 20, 47],⟨areaIndex (0,5,7),true,(79273/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[191, 8, 24, 226, 224, 208, 5],⟨areaIndex (4,7,8),true,(100943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[191, 34, 62, 225, 227, 10, 16],⟨areaIndex (3,7,8),true,(412/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[153, 208, 18, 57, 38, 23],⟨areaIndex (0,5,8),true,(135909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[154, 209, 19, 58, 16, 230],⟨areaIndex (1,5,8),true,(260937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[155, 210, 20, 59, 55, 214],⟨areaIndex (4,5,8),true,(106037/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(106037/1000000)⟩, ⟨areaIndex (1,5,8),true,(260937/1000000)⟩, ⟨areaIndex (0,5,8),true,(135909/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(412/3125)⟩, ⟨areaIndex (4,7,8),true,(100943/1000000)⟩, ⟨areaIndex (0,5,7),true,(79273/500000)⟩,
   ⟨areaIndex (0,4,7),true,(7169/20000)⟩, ⟨areaIndex (0,7,8),true,(149943/1000000)⟩, ⟨areaIndex (1,2,7),true,(63313/500000)⟩,
   ⟨areaIndex (0,4,7),false,(584111/1000000)⟩, ⟨areaIndex (4,8,9),true,(15313/100000)⟩, ⟨areaIndex (1,7,8),true,(108019/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[193, 19, 221, 37, 256, 28, 253],⟨areaIndex (0,1,7),true,(1934/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[194, 20, 222, 38, 157, 216],⟨areaIndex (3,5,7),false,(658087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[195, 2, 23, 34, 258, 30, 255],⟨areaIndex (0,1,8),true,(101761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[20, 39, 221, 224, 60, 63],⟨areaIndex (2,3,7),true,(9477/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[26, 40, 8, 4, 231, 61, 0],⟨areaIndex (2,3,8),true,(218927/1000000)⟩⟩, .regular ⟨.polynomial 36,[223, 9],⟨areaIndex (0,2,4),true,(700793/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 36],⟨areaIndex (0,4,9),true,(710733/1000000)⟩⟩, .regular ⟨.polynomial 38,[225, 10],⟨areaIndex (2,3,5),true,(73169/100000)⟩⟩,
   .regular ⟨.polynomial 39,[226, 12],⟨areaIndex (2,4,5),true,(700793/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 252, 238],⟨areaIndex (0,1,4),true,(194761/500000)⟩⟩,
   .regular ⟨.polynomial 41,[255, 12, 221],⟨areaIndex (0,3,5),true,(321909/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 250, 217],⟨areaIndex (0,5,9),true,(172273/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(172273/500000)⟩, ⟨areaIndex (0,3,5),true,(321909/1000000)⟩, ⟨areaIndex (0,1,4),true,(194761/500000)⟩,
   ⟨areaIndex (2,4,5),true,(700793/1000000)⟩, ⟨areaIndex (2,3,5),true,(73169/100000)⟩, ⟨areaIndex (0,4,9),true,(710733/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(700793/1000000)⟩, ⟨areaIndex (2,3,8),true,(218927/1000000)⟩, ⟨areaIndex (2,3,7),true,(9477/62500)⟩,
   ⟨areaIndex (0,1,8),true,(101761/500000)⟩, ⟨areaIndex (3,5,7),false,(658087/1000000)⟩, ⟨areaIndex (0,1,7),true,(1934/15625)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 43,[20, 46, 49],⟨areaIndex (1,2,4),true,(202563/500000)⟩⟩, .regular ⟨.polynomial 44,[21, 24, 231],⟨areaIndex (1,2,8),true,(65529/200000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 43, 26],⟨areaIndex (1,4,9),true,(88937/200000)⟩⟩, .regular ⟨.polynomial 46,[226, 18, 51],⟨areaIndex (3,5,7),true,(18641/50000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 255, 63, 22, 216],⟨areaIndex (0,2,7),true,(22701/200000)⟩⟩, .regular ⟨.polynomial 5,[273, 63, 11, 251, 215],⟨areaIndex (0,2,9),true,(96971/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[245, 237, 243, 9, 174],⟨areaIndex (2,4,9),true,(27071/250000)⟩⟩, .regular ⟨.polynomial 48,[11, 237, 14, 240, 36],⟨areaIndex (2,3,7),true,(38073/250000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 249, 263, 7, 225],⟨areaIndex (2,4,8),true,(71963/500000)⟩⟩, .regular ⟨.polynomial 49,[11, 233, 268, 6, 221],⟨areaIndex (1,3,4),true,(91061/500000)⟩⟩,
   .regular ⟨.polynomial 50,[265, 34, 15, 26, 31],⟨areaIndex (4,8,9),true,(3103/20000)⟩⟩, .regular ⟨.polynomial 51,[276, 15, 12, 41, 220],⟨areaIndex (0,2,5),true,(188481/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(188481/1000000)⟩, ⟨areaIndex (4,8,9),true,(3103/20000)⟩, ⟨areaIndex (1,3,4),true,(91061/500000)⟩,
   ⟨areaIndex (2,4,8),true,(71963/500000)⟩, ⟨areaIndex (2,3,7),true,(38073/250000)⟩, ⟨areaIndex (2,4,9),true,(27071/250000)⟩,
   ⟨areaIndex (0,2,9),true,(96971/1000000)⟩, ⟨areaIndex (0,2,7),true,(22701/200000)⟩, ⟨areaIndex (3,5,7),true,(18641/50000)⟩,
   ⟨areaIndex (1,4,9),true,(88937/200000)⟩, ⟨areaIndex (1,2,8),true,(65529/200000)⟩, ⟨areaIndex (1,2,4),true,(202563/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 52,[0, 235, 13, 45, 180],⟨areaIndex (0,5,8),true,(6893/50000)⟩⟩, .regular ⟨.polynomial 53,[43, 9, 257, 246, 181],⟨areaIndex (1,5,7),true,(5339/25000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 237, 47, 241, 182],⟨areaIndex (4,5,8),true,(106101/1000000)⟩⟩, .regular ⟨.polynomial 12,[31, 9, 245, 20, 6, 266, 42],⟨areaIndex (2,4,7),true,(140883/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[249, 61, 246, 260, 49, 259, 227],⟨areaIndex (5,7,8),true,(150149/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 50, 258, 5, 272, 47, 222],⟨areaIndex (0,1,8),true,(206311/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 251, 44, 48, 261, 21, 186],⟨areaIndex (1,4,7),true,(141559/1000000)⟩⟩, .regular ⟨.polynomial 56,[9, 52, 244, 49, 260, 23, 224],⟨areaIndex (1,3,8),true,(46261/250000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 243, 36, 24, 250, 247, 30],⟨areaIndex (2,4,8),true,(36321/250000)⟩⟩, .regular ⟨.polynomial 19,[289, 47, 27, 264, 23, 13, 231],⟨areaIndex (0,3,7),true,(35103/200000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 41, 27, 252, 16, 38, 238],⟨areaIndex (7,8,9),true,(52249/500000)⟩⟩, .regular ⟨.polynomial 57,[291, 47, 22, 274, 25, 252, 239],⟨areaIndex (1,7,9),true,(105247/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(105247/1000000)⟩, ⟨areaIndex (7,8,9),true,(52249/500000)⟩, ⟨areaIndex (0,3,7),true,(35103/200000)⟩,
   ⟨areaIndex (2,4,8),true,(36321/250000)⟩, ⟨areaIndex (1,3,8),true,(46261/250000)⟩, ⟨areaIndex (1,4,7),true,(141559/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(206311/1000000)⟩, ⟨areaIndex (5,7,8),true,(150149/1000000)⟩, ⟨areaIndex (2,4,7),true,(140883/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(106101/1000000)⟩, ⟨areaIndex (1,5,7),true,(5339/25000)⟩, ⟨areaIndex (0,5,8),true,(6893/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[6, 279, 265],⟨areaIndex (0,1,4),true,(392311/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 44, 255],⟨areaIndex (0,2,8),true,(11139/31250)⟩⟩,
   .regular ⟨.polynomial 58,[283, 13, 249],⟨areaIndex (0,3,5),true,(16193/50000)⟩⟩, .regular ⟨.polynomial 24,[5, 278, 52],⟨areaIndex (0,3,9),true,(210607/500000)⟩⟩,
   .regular ⟨.polynomial 61,[47, 279, 5],⟨areaIndex (0,8,9),true,(347441/1000000)⟩⟩, .regular ⟨.polynomial 26,[49, 272, 21],⟨areaIndex (1,2,3),true,(185959/500000)⟩⟩,
   .regular ⟨.polynomial 59,[273, 6, 55],⟨areaIndex (1,3,9),true,(175473/500000)⟩⟩, .regular ⟨.polynomial 29,[236, 15, 264],⟨areaIndex (4,5,7),false,(323847/500000)⟩⟩,
   .regular ⟨.polynomial 30,[265, 262, 15],⟨areaIndex (2,5,8),true,(336149/1000000)⟩⟩, .regular ⟨.polynomial 31,[256, 48, 16],⟨areaIndex (3,5,7),true,(374989/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 50, 17],⟨areaIndex (4,5,7),true,(357193/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(185959/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(185959/500000)⟩, ⟨areaIndex (4,5,7),true,(357193/1000000)⟩, ⟨areaIndex (3,5,7),true,(374989/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(336149/1000000)⟩, ⟨areaIndex (4,5,7),false,(323847/500000)⟩, ⟨areaIndex (1,3,9),true,(175473/500000)⟩,
   ⟨areaIndex (1,2,3),true,(185959/500000)⟩, ⟨areaIndex (0,8,9),true,(347441/1000000)⟩, ⟨areaIndex (0,3,9),true,(210607/500000)⟩,
   ⟨areaIndex (0,3,5),true,(16193/50000)⟩, ⟨areaIndex (0,2,8),true,(11139/31250)⟩, ⟨areaIndex (0,1,4),true,(392311/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[253, 277, 291, 18, 24, 0, 241],⟨areaIndex (2,5,8),false,(289593/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[254, 278, 292, 19, 9, 6, 261],⟨areaIndex (3,8,9),true,(42321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[205, 268, 57, 33, 297, 277, 263],⟨areaIndex (3,4,7),true,(125983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[206, 269, 58, 34, 11, 276, 1],⟨areaIndex (3,7,9),true,(154221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[207, 270, 59, 35, 45, 33, 29],⟨areaIndex (4,7,9),true,(204137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[255, 264, 28, 298, 52, 284, 27],⟨areaIndex (1,7,8),true,(10899/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[63, 58, 61, 297, 47, 1],⟨areaIndex (4,8,9),true,(155327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[255, 2, 294, 61, 255],⟨areaIndex (0,4,7),false,(583/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[256, 1, 15, 299, 256],⟨areaIndex (0,8,9),false,(63181/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 22, 296, 64, 313, 43, 291],⟨areaIndex (1,2,7),true,(63769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[257, 38, 289, 0, 28, 20, 303],⟨areaIndex (0,7,8),true,(9573/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[255, 7, 23, 290, 22, 306, 52],⟨areaIndex (0,4,7),true,(180431/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(180431/500000)⟩, ⟨areaIndex (0,7,8),true,(9573/62500)⟩, ⟨areaIndex (1,2,7),true,(63769/500000)⟩,
   ⟨areaIndex (0,8,9),false,(63181/100000)⟩, ⟨areaIndex (0,4,7),false,(583/1000)⟩, ⟨areaIndex (4,8,9),true,(155327/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(10899/100000)⟩, ⟨areaIndex (4,7,9),true,(204137/1000000)⟩, ⟨areaIndex (3,7,9),true,(154221/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(125983/1000000)⟩, ⟨areaIndex (3,8,9),true,(42321/250000)⟩, ⟨areaIndex (2,5,8),false,(289593/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[256, 8, 24, 291, 313, 21, 48],⟨areaIndex (0,5,7),true,(40187/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[257, 9, 25, 292, 290, 274, 6],⟨areaIndex (4,7,8),true,(50617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[257, 35, 63, 291, 293, 11, 16],⟨areaIndex (3,7,8),true,(13251/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[219, 274, 18, 58, 39, 24],⟨areaIndex (0,5,8),true,(139353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[220, 275, 19, 59, 16, 296],⟨areaIndex (1,5,8),true,(262751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[221, 276, 20, 60, 56, 280],⟨areaIndex (4,5,8),true,(106323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[259, 19, 287, 38, 322, 29, 319],⟨areaIndex (0,1,7),true,(4983/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[260, 20, 288, 39, 223, 282],⟨areaIndex (3,5,7),false,(328281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[261, 2, 23, 35, 324, 31, 321],⟨areaIndex (0,1,8),true,(25891/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[20, 40, 287, 290, 61, 64],⟨areaIndex (2,3,7),true,(477/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[26, 41, 8, 4, 297, 62, 0],⟨areaIndex (2,3,8),true,(219893/1000000)⟩⟩, .regular ⟨.polynomial 36,[289, 9],⟨areaIndex (0,2,4),true,(175271/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(175271/250000)⟩, ⟨areaIndex (2,3,8),true,(219893/1000000)⟩, ⟨areaIndex (2,3,7),true,(477/3125)⟩,
   ⟨areaIndex (0,1,8),true,(25891/125000)⟩, ⟨areaIndex (3,5,7),false,(328281/500000)⟩, ⟨areaIndex (0,1,7),true,(4983/40000)⟩,
   ⟨areaIndex (4,5,8),true,(106323/1000000)⟩, ⟨areaIndex (1,5,8),true,(262751/1000000)⟩, ⟨areaIndex (0,5,8),true,(139353/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(13251/100000)⟩, ⟨areaIndex (4,7,8),true,(50617/500000)⟩, ⟨areaIndex (0,5,7),true,(40187/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[10, 37],⟨areaIndex (0,4,9),true,(356291/500000)⟩⟩, .regular ⟨.polynomial 38,[291, 10],⟨areaIndex (2,3,5),true,(18309/25000)⟩⟩,
   .regular ⟨.polynomial 39,[292, 12],⟨areaIndex (2,4,5),true,(175271/250000)⟩⟩, .regular ⟨.polynomial 40,[6, 318, 304],⟨areaIndex (0,1,4),true,(49141/125000)⟩⟩,
   .regular ⟨.polynomial 41,[321, 12, 287],⟨areaIndex (0,3,5),true,(325353/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 316, 283],⟨areaIndex (0,5,9),true,(86687/250000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 47, 50],⟨areaIndex (1,2,4),true,(20499/50000)⟩⟩, .regular ⟨.polynomial 44,[21, 25, 297],⟨areaIndex (1,2,8),true,(41191/125000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 44, 27],⟨areaIndex (1,4,9),true,(450943/1000000)⟩⟩, .regular ⟨.polynomial 46,[292, 18, 52],⟨areaIndex (3,5,7),true,(375659/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 321, 64, 22, 282],⟨areaIndex (0,2,7),true,(113839/1000000)⟩⟩, .regular ⟨.polynomial 5,[339, 64, 11, 317, 281],⟨areaIndex (0,2,9),true,(97013/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(97013/1000000)⟩, ⟨areaIndex (0,2,7),true,(113839/1000000)⟩, ⟨areaIndex (3,5,7),true,(375659/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(450943/1000000)⟩, ⟨areaIndex (1,2,8),true,(41191/125000)⟩, ⟨areaIndex (1,2,4),true,(20499/50000)⟩,
   ⟨areaIndex (0,5,9),true,(86687/250000)⟩, ⟨areaIndex (0,3,5),true,(325353/1000000)⟩, ⟨areaIndex (0,1,4),true,(49141/125000)⟩,
   ⟨areaIndex (2,4,5),true,(175271/250000)⟩, ⟨areaIndex (2,3,5),true,(18309/25000)⟩, ⟨areaIndex (0,4,9),true,(356291/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 6,[311, 303, 309, 9, 240],⟨areaIndex (2,4,9),true,(54157/500000)⟩⟩, .regular ⟨.polynomial 48,[11, 303, 14, 306, 36],⟨areaIndex (2,3,7),true,(152903/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 298, 333, 5, 286],⟨areaIndex (1,3,4),true,(184487/1000000)⟩⟩, .regular ⟨.polynomial 50,[330, 34, 14, 25, 31],⟨areaIndex (4,8,9),true,(78149/500000)⟩⟩,
   .regular ⟨.polynomial 51,[341, 14, 11, 40, 285],⟨areaIndex (0,2,5),true,(190991/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 300, 12, 44, 245],⟨areaIndex (0,5,8),true,(35041/250000)⟩⟩,
   .regular ⟨.polynomial 53,[42, 8, 322, 311, 246],⟨areaIndex (1,5,7),true,(216183/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 302, 46, 306, 247],⟨areaIndex (4,5,8),true,(106353/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[30, 8, 310, 19, 59, 331, 35],⟨areaIndex (2,4,7),true,(70909/500000)⟩⟩, .regular ⟨.polynomial 14,[314, 61, 311, 325, 48, 324, 292],⟨areaIndex (5,7,8),true,(75529/500000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 49, 323, 5, 337, 46, 287],⟨areaIndex (0,1,8),true,(52321/250000)⟩⟩, .regular ⟨.polynomial 55,[8, 316, 44, 47, 326, 20, 251],⟨areaIndex (1,4,7),true,(71231/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(71231/500000)⟩, ⟨areaIndex (0,1,8),true,(52321/250000)⟩, ⟨areaIndex (5,7,8),true,(75529/500000)⟩,
   ⟨areaIndex (2,4,7),true,(70909/500000)⟩, ⟨areaIndex (4,5,8),true,(106353/1000000)⟩, ⟨areaIndex (1,5,7),true,(216183/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(35041/250000)⟩, ⟨areaIndex (0,2,5),true,(190991/1000000)⟩, ⟨areaIndex (4,8,9),true,(78149/500000)⟩,
   ⟨areaIndex (1,3,4),true,(184487/1000000)⟩, ⟨areaIndex (2,3,7),true,(152903/1000000)⟩, ⟨areaIndex (2,4,9),true,(54157/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 56,[9, 51, 309, 48, 325, 22, 289],⟨areaIndex (1,3,8),true,(186839/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 308, 35, 23, 315, 312, 29],⟨areaIndex (2,4,8),true,(73091/500000)⟩⟩,
   .regular ⟨.polynomial 19,[354, 47, 26, 329, 22, 12, 296],⟨areaIndex (0,3,7),true,(5519/31250)⟩⟩, .regular ⟨.polynomial 20,[14, 40, 26, 317, 15, 37, 303],⟨areaIndex (7,8,9),true,(105131/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[356, 47, 21, 339, 24, 317, 304],⟨areaIndex (1,7,9),true,(106257/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 344, 330],⟨areaIndex (0,1,4),true,(98821/250000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 43, 320],⟨areaIndex (0,2,8),true,(360007/1000000)⟩⟩, .regular ⟨.polynomial 58,[348, 13, 314],⟨areaIndex (0,3,5),true,(81541/250000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 343, 52],⟨areaIndex (0,3,9),true,(423829/1000000)⟩⟩, .regular ⟨.polynomial 61,[46, 344, 5],⟨areaIndex (0,8,9),true,(351299/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[48, 337, 20],⟨areaIndex (1,2,3),true,(373441/1000000)⟩⟩, .regular ⟨.polynomial 59,[338, 6, 55],⟨areaIndex (1,3,9),true,(176739/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(176739/500000)⟩, ⟨areaIndex (1,2,3),true,(373441/1000000)⟩, ⟨areaIndex (0,8,9),true,(351299/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(423829/1000000)⟩, ⟨areaIndex (0,3,5),true,(81541/250000)⟩, ⟨areaIndex (0,2,8),true,(360007/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(98821/250000)⟩, ⟨areaIndex (1,7,9),true,(106257/1000000)⟩, ⟨areaIndex (7,8,9),true,(105131/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(5519/31250)⟩, ⟨areaIndex (2,4,8),true,(73091/500000)⟩, ⟨areaIndex (1,3,8),true,(186839/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 29,[301, 15, 329],⟨areaIndex (4,5,7),false,(646759/1000000)⟩⟩, .regular ⟨.polynomial 30,[330, 327, 15],⟨areaIndex (2,5,8),true,(168529/500000)⟩⟩,
   .regular ⟨.polynomial 31,[321, 47, 16],⟨areaIndex (3,5,7),true,(47071/125000)⟩⟩, .regular ⟨.polynomial 32,[19, 49, 17],⟨areaIndex (4,5,7),true,(71729/200000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(373441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[318, 342, 356, 18, 24, 0, 306],⟨areaIndex (2,5,8),false,(578661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[319, 343, 357, 19, 9, 6, 326],⟨areaIndex (3,8,9),true,(169953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[270, 333, 56, 32, 362, 342, 328],⟨areaIndex (3,4,7),true,(126111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[271, 334, 57, 33, 11, 341, 1],⟨areaIndex (3,7,9),true,(3869/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[272, 335, 58, 34, 44, 32, 29],⟨areaIndex (4,7,9),true,(102327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[320, 329, 28, 363, 51, 349, 27],⟨areaIndex (1,7,8),true,(13669/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[63, 57, 60, 362, 46, 1],⟨areaIndex (4,8,9),true,(156381/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(156381/1000000)⟩, ⟨areaIndex (1,7,8),true,(13669/125000)⟩, ⟨areaIndex (4,7,9),true,(102327/500000)⟩,
   ⟨areaIndex (3,7,9),true,(3869/25000)⟩, ⟨areaIndex (3,4,7),true,(126111/1000000)⟩, ⟨areaIndex (3,8,9),true,(169953/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(578661/1000000)⟩, ⟨areaIndex (1,2,5),true,(373441/1000000)⟩, ⟨areaIndex (4,5,7),true,(71729/200000)⟩,
   ⟨areaIndex (3,5,7),true,(47071/125000)⟩, ⟨areaIndex (2,5,8),true,(168529/500000)⟩, ⟨areaIndex (4,5,7),false,(646759/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[320, 2, 359, 60, 320],⟨areaIndex (0,4,7),false,(582483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[321, 1, 15, 364, 321],⟨areaIndex (0,8,9),false,(157689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 22, 361, 63, 378, 42, 356],⟨areaIndex (1,2,7),true,(63937/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[322, 37, 354, 0, 28, 20, 368],⟨areaIndex (0,7,8),true,(193/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[320, 7, 23, 355, 22, 371, 51],⟨areaIndex (0,4,7),true,(180923/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[321, 8, 24, 356, 378, 21, 47],⟨areaIndex (0,5,7),true,(80859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[322, 9, 25, 357, 355, 339, 6],⟨areaIndex (4,7,8),true,(101373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[322, 35, 62, 356, 358, 11, 16],⟨areaIndex (3,7,8),true,(66391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[284, 339, 18, 57, 39, 24],⟨areaIndex (0,5,8),true,(17599/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[285, 340, 19, 58, 16, 361],⟨areaIndex (1,5,8),true,(131757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[286, 341, 20, 59, 55, 345],⟨areaIndex (4,5,8),true,(53223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[324, 19, 352, 38, 387, 29, 384],⟨areaIndex (0,1,7),true,(15611/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(15611/125000)⟩, ⟨areaIndex (4,5,8),true,(53223/500000)⟩, ⟨areaIndex (1,5,8),true,(131757/500000)⟩,
   ⟨areaIndex (0,5,8),true,(17599/125000)⟩, ⟨areaIndex (3,7,8),true,(66391/500000)⟩, ⟨areaIndex (4,7,8),true,(101373/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(80859/500000)⟩, ⟨areaIndex (0,4,7),true,(180923/500000)⟩, ⟨areaIndex (0,7,8),true,(193/1250)⟩,
   ⟨areaIndex (1,2,7),true,(63937/500000)⟩, ⟨areaIndex (0,8,9),false,(157689/250000)⟩, ⟨areaIndex (0,4,7),false,(582483/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[325, 20, 353, 39, 288, 347],⟨areaIndex (3,5,7),false,(1639/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 39, 351, 354, 59, 62],⟨areaIndex (2,3,7),true,(76521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[25, 40, 7, 3, 361, 60, 0],⟨areaIndex (2,3,8),true,(220349/1000000)⟩⟩, .regular ⟨.polynomial 36,[353, 8],⟨areaIndex (0,2,4),true,(701223/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 36],⟨areaIndex (0,4,9),true,(356677/500000)⟩⟩, .regular ⟨.polynomial 38,[355, 9],⟨areaIndex (2,3,5),true,(91579/125000)⟩⟩,
   .regular ⟨.polynomial 39,[356, 11],⟨areaIndex (2,4,5),true,(701223/1000000)⟩⟩, .regular ⟨.polynomial 41,[384, 10, 350],⟨areaIndex (0,3,5),true,(40849/125000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 379, 346],⟨areaIndex (0,5,9),true,(173859/500000)⟩⟩, .regular ⟨.polynomial 43,[18, 45, 48],⟨areaIndex (1,2,4),true,(206077/500000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 23, 360],⟨areaIndex (1,2,8),true,(165113/500000)⟩⟩, .regular ⟨.polynomial 45,[47, 42, 25],⟨areaIndex (1,4,9),true,(453373/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(453373/1000000)⟩, ⟨areaIndex (1,2,8),true,(165113/500000)⟩, ⟨areaIndex (1,2,4),true,(206077/500000)⟩,
   ⟨areaIndex (0,5,9),true,(173859/500000)⟩, ⟨areaIndex (0,3,5),true,(40849/125000)⟩, ⟨areaIndex (2,4,5),true,(701223/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(91579/125000)⟩, ⟨areaIndex (0,4,9),true,(356677/500000)⟩, ⟨areaIndex (0,2,4),true,(701223/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(220349/1000000)⟩, ⟨areaIndex (2,3,7),true,(76521/500000)⟩, ⟨areaIndex (3,5,7),false,(1639/2500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 46,[355, 16, 50],⟨areaIndex (3,5,7),true,(9421/25000)⟩⟩, .regular ⟨.polynomial 4,[9, 384, 61, 20, 345],⟨areaIndex (0,2,7),true,(113979/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[402, 61, 10, 380, 344],⟨areaIndex (0,2,9),true,(48517/500000)⟩⟩, .regular ⟨.polynomial 6,[374, 366, 372, 8, 303],⟨areaIndex (2,4,9),true,(13541/125000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 366, 13, 369, 34],⟨areaIndex (2,3,7),true,(153159/1000000)⟩⟩, .regular ⟨.polynomial 49,[47, 361, 396, 5, 349],⟨areaIndex (1,3,4),true,(37097/200000)⟩⟩,
   .regular ⟨.polynomial 50,[393, 32, 13, 23, 29],⟨areaIndex (4,8,9),true,(19603/125000)⟩⟩, .regular ⟨.polynomial 51,[404, 13, 11, 38, 348],⟨areaIndex (0,2,5),true,(9603/50000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 363, 12, 42, 308],⟨areaIndex (0,5,8),true,(70567/500000)⟩⟩, .regular ⟨.polynomial 53,[40, 8, 385, 374, 309],⟨areaIndex (1,5,7),true,(2173/10000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 365, 44, 369, 310],⟨areaIndex (4,5,8),true,(106461/1000000)⟩⟩, .regular ⟨.polynomial 12,[28, 8, 373, 18, 57, 394, 33],⟨areaIndex (2,4,7),true,(71163/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(71163/500000)⟩, ⟨areaIndex (4,5,8),true,(106461/1000000)⟩, ⟨areaIndex (1,5,7),true,(2173/10000)⟩,
   ⟨areaIndex (0,5,8),true,(70567/500000)⟩, ⟨areaIndex (0,2,5),true,(9603/50000)⟩, ⟨areaIndex (4,8,9),true,(19603/125000)⟩,
   ⟨areaIndex (1,3,4),true,(37097/200000)⟩, ⟨areaIndex (2,3,7),true,(153159/1000000)⟩, ⟨areaIndex (2,4,9),true,(13541/125000)⟩,
   ⟨areaIndex (0,2,9),true,(48517/500000)⟩, ⟨areaIndex (0,2,7),true,(113979/1000000)⟩, ⟨areaIndex (3,5,7),true,(9421/25000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 14,[377, 59, 374, 388, 46, 387, 355],⟨areaIndex (5,7,8),true,(7571/50000)⟩⟩, .regular ⟨.polynomial 54,[55, 47, 386, 5, 400, 44, 350],⟨areaIndex (0,1,8),true,(210787/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 379, 42, 45, 389, 19, 314],⟨areaIndex (1,4,7),true,(142843/1000000)⟩⟩, .regular ⟨.polynomial 56,[9, 49, 372, 46, 388, 21, 352],⟨areaIndex (1,3,8),true,(469/2500)⟩⟩,
   .regular ⟨.polynomial 60,[4, 371, 33, 22, 378, 375, 27],⟨areaIndex (2,4,8),true,(73333/500000)⟩⟩, .regular ⟨.polynomial 19,[417, 45, 25, 392, 59, 12, 359],⟨areaIndex (0,3,7),true,(44299/250000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 38, 25, 380, 15, 35, 366],⟨areaIndex (7,8,9),true,(13173/125000)⟩⟩, .regular ⟨.polynomial 57,[419, 45, 21, 402, 61, 380, 367],⟨areaIndex (1,7,9),true,(6673/62500)⟩⟩,
   .regular ⟨.polynomial 22,[6, 407, 393],⟨areaIndex (0,1,4),true,(396787/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 41, 383],⟨areaIndex (0,2,8),true,(361379/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[411, 13, 377],⟨areaIndex (0,3,5),true,(163567/500000)⟩⟩, .regular ⟨.polynomial 24,[5, 406, 50],⟨areaIndex (0,3,9),true,(106239/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(106239/250000)⟩, ⟨areaIndex (0,3,5),true,(163567/500000)⟩, ⟨areaIndex (0,2,8),true,(361379/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(396787/1000000)⟩, ⟨areaIndex (1,7,9),true,(6673/62500)⟩, ⟨areaIndex (7,8,9),true,(13173/125000)⟩,
   ⟨areaIndex (0,3,7),true,(44299/250000)⟩, ⟨areaIndex (2,4,8),true,(73333/500000)⟩, ⟨areaIndex (1,3,8),true,(469/2500)⟩,
   ⟨areaIndex (1,4,7),true,(142843/1000000)⟩, ⟨areaIndex (0,1,8),true,(210787/1000000)⟩, ⟨areaIndex (5,7,8),true,(7571/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 61,[44, 407, 5],⟨areaIndex (0,8,9),true,(22049/62500)⟩⟩, .regular ⟨.polynomial 26,[46, 400, 20],⟨areaIndex (1,2,3),true,(374033/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[401, 6, 53],⟨areaIndex (1,3,9),true,(11079/31250)⟩⟩, .regular ⟨.polynomial 29,[364, 15, 392],⟨areaIndex (4,5,7),false,(646251/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[393, 390, 15],⟨areaIndex (2,5,8),true,(16871/50000)⟩⟩, .regular ⟨.polynomial 31,[384, 45, 16],⟨areaIndex (3,5,7),true,(188601/500000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 47, 17],⟨areaIndex (4,5,7),true,(179627/500000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(374033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[381, 405, 419, 18, 24, 0, 369],⟨areaIndex (2,5,8),false,(115689/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[382, 406, 420, 19, 9, 6, 389],⟨areaIndex (3,8,9),true,(170237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[333, 396, 54, 32, 425, 405, 391],⟨areaIndex (3,4,7),true,(1577/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[334, 397, 55, 33, 11, 404, 1],⟨areaIndex (3,7,9),true,(154991/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(154991/1000000)⟩, ⟨areaIndex (3,4,7),true,(1577/12500)⟩, ⟨areaIndex (3,8,9),true,(170237/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(115689/200000)⟩, ⟨areaIndex (1,2,5),true,(374033/1000000)⟩, ⟨areaIndex (4,5,7),true,(179627/500000)⟩,
   ⟨areaIndex (3,5,7),true,(188601/500000)⟩, ⟨areaIndex (2,5,8),true,(16871/50000)⟩, ⟨areaIndex (4,5,7),false,(646251/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(11079/31250)⟩, ⟨areaIndex (1,2,3),true,(374033/1000000)⟩, ⟨areaIndex (0,8,9),true,(22049/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[335, 398, 56, 34, 43, 32, 29],⟨areaIndex (4,7,9),true,(2561/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[383, 392, 28, 426, 49, 412, 27],⟨areaIndex (1,7,8),true,(109503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[61, 55, 58, 425, 45, 1],⟨areaIndex (4,8,9),true,(7843/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[383, 2, 422, 58, 383],⟨areaIndex (0,4,7),false,(582257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[384, 1, 15, 427, 384],⟨areaIndex (0,8,9),false,(630277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 22, 424, 61, 441, 42, 419],⟨areaIndex (1,2,7),true,(128003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[385, 37, 417, 0, 28, 20, 431],⟨areaIndex (0,7,8),true,(77479/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[383, 7, 23, 418, 22, 434, 50],⟨areaIndex (0,4,7),true,(362317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[384, 8, 24, 419, 441, 21, 47],⟨areaIndex (0,5,7),true,(162163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[385, 9, 25, 420, 418, 402, 6],⟨areaIndex (4,7,8),true,(25359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[385, 35, 60, 419, 421, 11, 16],⟨areaIndex (3,7,8),true,(132893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[347, 402, 18, 56, 39, 24],⟨areaIndex (0,5,8),true,(8837/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(8837/62500)⟩, ⟨areaIndex (3,7,8),true,(132893/1000000)⟩, ⟨areaIndex (4,7,8),true,(25359/250000)⟩,
   ⟨areaIndex (0,5,7),true,(162163/1000000)⟩, ⟨areaIndex (0,4,7),true,(362317/1000000)⟩, ⟨areaIndex (0,7,8),true,(77479/500000)⟩,
   ⟨areaIndex (1,2,7),true,(128003/1000000)⟩, ⟨areaIndex (0,8,9),false,(630277/1000000)⟩, ⟨areaIndex (0,4,7),false,(582257/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(7843/50000)⟩, ⟨areaIndex (1,7,8),true,(109503/1000000)⟩, ⟨areaIndex (4,7,9),true,(2561/12500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[348, 403, 19, 57, 16, 424],⟨areaIndex (1,5,8),true,(263817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[349, 404, 20, 58, 54, 408],⟨areaIndex (4,5,8),true,(53249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[387, 19, 415, 38, 450, 29, 447],⟨areaIndex (0,1,7),true,(125047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[388, 20, 416, 39, 351, 410],⟨areaIndex (3,5,7),false,(655077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 39, 414, 417, 58, 61],⟨areaIndex (2,3,7),true,(2394/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[25, 40, 7, 3, 424, 59, 0],⟨areaIndex (2,3,8),true,(220563/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[416, 8],⟨areaIndex (0,2,4),true,(350643/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 36],⟨areaIndex (0,4,9),true,(71367/100000)⟩⟩,
   .regular ⟨.polynomial 38,[418, 9],⟨areaIndex (2,3,5),true,(732743/1000000)⟩⟩, .regular ⟨.polynomial 39,[419, 11],⟨areaIndex (2,4,5),true,(350643/500000)⟩⟩,
   .regular ⟨.polynomial 41,[447, 10, 413],⟨areaIndex (0,3,5),true,(10231/31250)⟩⟩, .regular ⟨.polynomial 42,[14, 442, 409],⟨areaIndex (0,5,9),true,(348163/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(348163/1000000)⟩, ⟨areaIndex (0,3,5),true,(10231/31250)⟩, ⟨areaIndex (2,4,5),true,(350643/500000)⟩,
   ⟨areaIndex (2,3,5),true,(732743/1000000)⟩, ⟨areaIndex (0,4,9),true,(71367/100000)⟩, ⟨areaIndex (0,2,4),true,(350643/500000)⟩,
   ⟨areaIndex (2,3,8),true,(220563/1000000)⟩, ⟨areaIndex (2,3,7),true,(2394/15625)⟩, ⟨areaIndex (3,5,7),false,(655077/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(125047/1000000)⟩, ⟨areaIndex (4,5,8),true,(53249/500000)⟩, ⟨areaIndex (1,5,8),true,(263817/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 43,[18, 45, 48],⟨areaIndex (1,2,4),true,(103293/250000)⟩⟩, .regular ⟨.polynomial 44,[19, 23, 423],⟨areaIndex (1,2,8),true,(165253/500000)⟩⟩,
   .regular ⟨.polynomial 45,[47, 42, 25],⟨areaIndex (1,4,9),true,(454491/1000000)⟩⟩, .regular ⟨.polynomial 46,[418, 16, 50],⟨areaIndex (3,5,7),true,(377313/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 447, 61, 20, 408],⟨areaIndex (0,2,7),true,(57023/500000)⟩⟩, .regular ⟨.polynomial 5,[465, 61, 10, 443, 407],⟨areaIndex (0,2,9),true,(97043/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[437, 429, 435, 8, 366],⟨areaIndex (2,4,9),true,(54167/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 429, 13, 432, 34],⟨areaIndex (2,3,7),true,(38317/250000)⟩⟩,
   .regular ⟨.polynomial 49,[47, 424, 459, 5, 412],⟨areaIndex (1,3,4),true,(92999/500000)⟩⟩, .regular ⟨.polynomial 50,[456, 32, 13, 23, 29],⟨areaIndex (4,8,9),true,(157053/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[467, 13, 11, 38, 411],⟨areaIndex (0,2,5),true,(48123/250000)⟩⟩, .regular ⟨.polynomial 52,[0, 426, 12, 42, 371],⟨areaIndex (0,5,8),true,(35383/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(35383/250000)⟩, ⟨areaIndex (0,2,5),true,(48123/250000)⟩, ⟨areaIndex (4,8,9),true,(157053/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(92999/500000)⟩, ⟨areaIndex (2,3,7),true,(38317/250000)⟩, ⟨areaIndex (2,4,9),true,(54167/500000)⟩,
   ⟨areaIndex (0,2,9),true,(97043/1000000)⟩, ⟨areaIndex (0,2,7),true,(57023/500000)⟩, ⟨areaIndex (3,5,7),true,(377313/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(454491/1000000)⟩, ⟨areaIndex (1,2,8),true,(165253/500000)⟩, ⟨areaIndex (1,2,4),true,(103293/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 53,[40, 8, 448, 437, 372],⟨areaIndex (1,5,7),true,(217741/1000000)⟩⟩, .regular ⟨.polynomial 9,[15, 428, 44, 432, 373],⟨areaIndex (4,5,8),true,(13313/125000)⟩⟩,
   .regular ⟨.polynomial 12,[28, 8, 436, 18, 57, 457, 33],⟨areaIndex (2,4,7),true,(35641/250000)⟩⟩, .regular ⟨.polynomial 14,[440, 59, 437, 451, 46, 450, 418],⟨areaIndex (5,7,8),true,(151571/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[55, 47, 449, 5, 463, 44, 413],⟨areaIndex (0,1,8),true,(13227/62500)⟩⟩, .regular ⟨.polynomial 55,[8, 442, 42, 45, 452, 19, 377],⟨areaIndex (1,4,7),true,(35751/250000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 49, 435, 46, 451, 21, 415],⟨areaIndex (1,3,8),true,(93973/500000)⟩⟩, .regular ⟨.polynomial 60,[4, 434, 33, 22, 441, 438, 27],⟨areaIndex (2,4,8),true,(18363/125000)⟩⟩,
   .regular ⟨.polynomial 19,[480, 45, 25, 455, 59, 12, 422],⟨areaIndex (0,3,7),true,(88781/500000)⟩⟩, .regular ⟨.polynomial 20,[14, 38, 25, 443, 15, 35, 429],⟨areaIndex (7,8,9),true,(21099/200000)⟩⟩,
   .regular ⟨.polynomial 57,[482, 45, 21, 465, 61, 443, 430],⟨areaIndex (1,7,9),true,(53529/500000)⟩⟩, .regular ⟨.polynomial 22,[6, 470, 456],⟨areaIndex (0,1,4),true,(6213/15625)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(6213/15625)⟩, ⟨areaIndex (1,7,9),true,(53529/500000)⟩, ⟨areaIndex (7,8,9),true,(21099/200000)⟩,
   ⟨areaIndex (0,3,7),true,(88781/500000)⟩, ⟨areaIndex (2,4,8),true,(18363/125000)⟩, ⟨areaIndex (1,3,8),true,(93973/500000)⟩,
   ⟨areaIndex (1,4,7),true,(35751/250000)⟩, ⟨areaIndex (0,1,8),true,(13227/62500)⟩, ⟨areaIndex (5,7,8),true,(151571/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(35641/250000)⟩, ⟨areaIndex (4,5,8),true,(13313/125000)⟩, ⟨areaIndex (1,5,7),true,(217741/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 23,[19, 41, 446],⟨areaIndex (0,2,8),true,(90501/250000)⟩⟩, .regular ⟨.polynomial 58,[474, 13, 440],⟨areaIndex (0,3,5),true,(81883/250000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 469, 50],⟨areaIndex (0,3,9),true,(425553/1000000)⟩⟩, .regular ⟨.polynomial 61,[44, 470, 5],⟨areaIndex (0,8,9),true,(353453/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[46, 463, 20],⟨areaIndex (1,2,3),true,(374271/1000000)⟩⟩, .regular ⟨.polynomial 59,[464, 6, 53],⟨areaIndex (1,3,9),true,(355049/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[427, 15, 455],⟨areaIndex (4,5,7),false,(646013/1000000)⟩⟩, .regular ⟨.polynomial 30,[456, 453, 15],⟨areaIndex (2,5,8),true,(337571/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[447, 45, 16],⟨areaIndex (3,5,7),true,(47183/125000)⟩⟩, .regular ⟨.polynomial 32,[19, 47, 17],⟨areaIndex (4,5,7),true,(359511/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(374271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[444, 468, 482, 18, 24, 0, 432],⟨areaIndex (2,5,8),false,(578357/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(578357/1000000)⟩, ⟨areaIndex (1,2,5),true,(374271/1000000)⟩, ⟨areaIndex (4,5,7),true,(359511/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(47183/125000)⟩, ⟨areaIndex (2,5,8),true,(337571/1000000)⟩, ⟨areaIndex (4,5,7),false,(646013/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(355049/1000000)⟩, ⟨areaIndex (1,2,3),true,(374271/1000000)⟩, ⟨areaIndex (0,8,9),true,(353453/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(425553/1000000)⟩, ⟨areaIndex (0,3,5),true,(81883/250000)⟩, ⟨areaIndex (0,2,8),true,(90501/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[445, 469, 483, 19, 9, 6, 452],⟨areaIndex (3,8,9),true,(85191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[396, 459, 54, 32, 488, 468, 454],⟨areaIndex (3,4,7),true,(63091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[397, 460, 55, 33, 11, 467, 1],⟨areaIndex (3,7,9),true,(155111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[398, 461, 56, 34, 43, 32, 29],⟨areaIndex (4,7,9),true,(12811/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[446, 455, 28, 489, 49, 475, 27],⟨areaIndex (1,7,8),true,(109567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[61, 55, 58, 488, 45, 1],⟨areaIndex (4,8,9),true,(157069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[446, 2, 485, 58, 446],⟨areaIndex (0,4,7),false,(582161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[447, 1, 15, 490, 447],⟨areaIndex (0,8,9),false,(157517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 22, 487, 61, 504, 42, 482],⟨areaIndex (1,2,7),true,(16007/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[448, 37, 480, 0, 28, 20, 494],⟨areaIndex (0,7,8),true,(155247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[446, 7, 23, 481, 22, 497, 50],⟨areaIndex (0,4,7),true,(72513/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[447, 8, 24, 482, 504, 21, 47],⟨areaIndex (0,5,7),true,(81189/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(81189/500000)⟩, ⟨areaIndex (0,4,7),true,(72513/200000)⟩, ⟨areaIndex (0,7,8),true,(155247/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(16007/125000)⟩, ⟨areaIndex (0,8,9),false,(157517/250000)⟩, ⟨areaIndex (0,4,7),false,(582161/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(157069/1000000)⟩, ⟨areaIndex (1,7,8),true,(109567/1000000)⟩, ⟨areaIndex (4,7,9),true,(12811/62500)⟩,
   ⟨areaIndex (3,7,9),true,(155111/1000000)⟩, ⟨areaIndex (3,4,7),true,(63091/500000)⟩, ⟨areaIndex (3,8,9),true,(85191/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[448, 9, 25, 483, 481, 465, 6],⟨areaIndex (4,7,8),true,(12683/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[448, 35, 60, 482, 484, 11, 16],⟨areaIndex (3,7,8),true,(66469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[410, 465, 18, 56, 39, 24],⟨areaIndex (0,5,8),true,(141639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[411, 466, 19, 57, 16, 487],⟨areaIndex (1,5,8),true,(131971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[412, 467, 20, 58, 54, 471],⟨areaIndex (4,5,8),true,(2663/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[450, 19, 478, 38, 513, 29, 510],⟨areaIndex (0,1,7),true,(7821/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[451, 20, 479, 39, 414, 473],⟨areaIndex (3,5,7),false,(40927/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 39, 477, 480, 58, 61],⟨areaIndex (2,3,7),true,(153291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[25, 40, 7, 3, 487, 59, 0],⟨areaIndex (2,3,8),true,(110329/500000)⟩⟩, .regular ⟨.polynomial 36,[479, 8],⟨areaIndex (0,2,4),true,(350657/500000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 36],⟨areaIndex (0,4,9),true,(713809/1000000)⟩⟩, .regular ⟨.polynomial 38,[481, 9],⟨areaIndex (2,3,5),true,(183197/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(183197/250000)⟩, ⟨areaIndex (0,4,9),true,(713809/1000000)⟩, ⟨areaIndex (0,2,4),true,(350657/500000)⟩,
   ⟨areaIndex (2,3,8),true,(110329/500000)⟩, ⟨areaIndex (2,3,7),true,(153291/1000000)⟩, ⟨areaIndex (3,5,7),false,(40927/62500)⟩,
   ⟨areaIndex (0,1,7),true,(7821/62500)⟩, ⟨areaIndex (4,5,8),true,(2663/25000)⟩, ⟨areaIndex (1,5,8),true,(131971/500000)⟩,
   ⟨areaIndex (0,5,8),true,(141639/1000000)⟩, ⟨areaIndex (3,7,8),true,(66469/500000)⟩, ⟨areaIndex (4,7,8),true,(12683/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 39,[482, 11],⟨areaIndex (2,4,5),true,(350657/500000)⟩⟩, .regular ⟨.polynomial 41,[510, 10, 476],⟨areaIndex (0,3,5),true,(327639/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 505, 472],⟨areaIndex (0,5,9),true,(174189/500000)⟩⟩, .regular ⟨.polynomial 43,[18, 45, 48],⟨areaIndex (1,2,4),true,(51703/125000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 23, 486],⟨areaIndex (1,2,8),true,(330623/1000000)⟩⟩, .regular ⟨.polynomial 45,[47, 42, 25],⟨areaIndex (1,4,9),true,(227519/500000)⟩⟩,
   .regular ⟨.polynomial 46,[481, 16, 50],⟨areaIndex (3,5,7),true,(377509/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 510, 61, 20, 471],⟨areaIndex (0,2,7),true,(713/6250)⟩⟩,
   .regular ⟨.polynomial 5,[528, 61, 10, 506, 470],⟨areaIndex (0,2,9),true,(97047/1000000)⟩⟩, .regular ⟨.polynomial 6,[500, 492, 498, 8, 429],⟨areaIndex (2,4,9),true,(108337/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 492, 13, 495, 34],⟨areaIndex (2,3,7),true,(76657/500000)⟩⟩, .regular ⟨.polynomial 49,[47, 487, 522, 5, 475],⟨areaIndex (1,3,4),true,(186261/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(186261/1000000)⟩, ⟨areaIndex (2,3,7),true,(76657/500000)⟩, ⟨areaIndex (2,4,9),true,(108337/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(97047/1000000)⟩, ⟨areaIndex (0,2,7),true,(713/6250)⟩, ⟨areaIndex (3,5,7),true,(377509/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(227519/500000)⟩, ⟨areaIndex (1,2,8),true,(330623/1000000)⟩, ⟨areaIndex (1,2,4),true,(51703/125000)⟩,
   ⟨areaIndex (0,5,9),true,(174189/500000)⟩, ⟨areaIndex (0,3,5),true,(327639/1000000)⟩, ⟨areaIndex (2,4,5),true,(350657/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 50,[519, 32, 13, 23, 29],⟨areaIndex (4,8,9),true,(157153/1000000)⟩⟩, .regular ⟨.polynomial 51,[530, 13, 11, 38, 474],⟨areaIndex (0,2,5),true,(48167/250000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 489, 12, 42, 434],⟨areaIndex (0,5,8),true,(141697/1000000)⟩⟩, .regular ⟨.polynomial 53,[40, 8, 511, 500, 435],⟨areaIndex (1,5,7),true,(681/3125)⟩⟩,
   .regular ⟨.polynomial 9,[15, 491, 44, 495, 436],⟨areaIndex (4,5,8),true,(53261/500000)⟩⟩, .regular ⟨.polynomial 12,[28, 8, 499, 18, 57, 520, 33],⟨areaIndex (2,4,7),true,(8917/62500)⟩⟩,
   .regular ⟨.polynomial 14,[503, 59, 500, 514, 46, 513, 481],⟨areaIndex (5,7,8),true,(151637/1000000)⟩⟩, .regular ⟨.polynomial 54,[55, 47, 512, 5, 526, 44, 476],⟨areaIndex (0,1,8),true,(53017/250000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 505, 42, 45, 515, 19, 440],⟨areaIndex (1,4,7),true,(35769/250000)⟩⟩, .regular ⟨.polynomial 56,[9, 49, 498, 46, 514, 21, 478],⟨areaIndex (1,3,8),true,(188109/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 497, 33, 22, 504, 501, 27],⟨areaIndex (2,4,8),true,(147013/1000000)⟩⟩, .regular ⟨.polynomial 19,[543, 45, 25, 518, 59, 12, 485],⟨areaIndex (0,3,7),true,(88879/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(88879/500000)⟩, ⟨areaIndex (2,4,8),true,(147013/1000000)⟩, ⟨areaIndex (1,3,8),true,(188109/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(35769/250000)⟩, ⟨areaIndex (0,1,8),true,(53017/250000)⟩, ⟨areaIndex (5,7,8),true,(151637/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(8917/62500)⟩, ⟨areaIndex (4,5,8),true,(53261/500000)⟩, ⟨areaIndex (1,5,7),true,(681/3125)⟩,
   ⟨areaIndex (0,5,8),true,(141697/1000000)⟩, ⟨areaIndex (0,2,5),true,(48167/250000)⟩, ⟨areaIndex (4,8,9),true,(157153/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 20,[14, 38, 25, 506, 15, 35, 492],⟨areaIndex (7,8,9),true,(105549/1000000)⟩⟩, .regular ⟨.polynomial 57,[545, 45, 21, 528, 61, 506, 493],⟨areaIndex (1,7,9),true,(21441/200000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 533, 519],⟨areaIndex (0,1,4),true,(99517/250000)⟩⟩, .regular ⟨.polynomial 23,[19, 41, 509],⟨areaIndex (0,2,8),true,(362327/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[537, 13, 503],⟨areaIndex (0,3,5),true,(327697/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 532, 50],⟨areaIndex (0,3,9),true,(425869/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[44, 533, 5],⟨areaIndex (0,8,9),true,(88449/250000)⟩⟩, .regular ⟨.polynomial 26,[46, 526, 20],⟨areaIndex (1,2,3),true,(37437/100000)⟩⟩,
   .regular ⟨.polynomial 59,[527, 6, 53],⟨areaIndex (1,3,9),true,(88829/250000)⟩⟩, .regular ⟨.polynomial 29,[490, 15, 518],⟨areaIndex (4,5,7),false,(129181/200000)⟩⟩,
   .regular ⟨.polynomial 30,[519, 516, 15],⟨areaIndex (2,5,8),true,(337637/1000000)⟩⟩, .regular ⟨.polynomial 31,[510, 45, 16],⟨areaIndex (3,5,7),true,(15103/40000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(15103/40000)⟩, ⟨areaIndex (2,5,8),true,(337637/1000000)⟩, ⟨areaIndex (4,5,7),false,(129181/200000)⟩,
   ⟨areaIndex (1,3,9),true,(88829/250000)⟩, ⟨areaIndex (1,2,3),true,(37437/100000)⟩, ⟨areaIndex (0,8,9),true,(88449/250000)⟩,
   ⟨areaIndex (0,3,9),true,(425869/1000000)⟩, ⟨areaIndex (0,3,5),true,(327697/1000000)⟩, ⟨areaIndex (0,2,8),true,(362327/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(99517/250000)⟩, ⟨areaIndex (1,7,9),true,(21441/200000)⟩, ⟨areaIndex (7,8,9),true,(105549/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 32,[19, 47, 17],⟨areaIndex (4,5,7),true,(359623/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(37437/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[507, 531, 545, 18, 24, 0, 495],⟨areaIndex (2,5,8),false,(289161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[508, 532, 546, 19, 9, 6, 515],⟨areaIndex (3,8,9),true,(85229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[459, 522, 54, 32, 551, 531, 517],⟨areaIndex (3,4,7),true,(63097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[460, 523, 55, 33, 11, 530, 1],⟨areaIndex (3,7,9),true,(6207/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[461, 524, 56, 34, 43, 32, 29],⟨areaIndex (4,7,9),true,(102509/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[509, 518, 28, 552, 49, 538, 27],⟨areaIndex (1,7,8),true,(21919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[61, 55, 58, 551, 45, 1],⟨areaIndex (4,8,9),true,(3929/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[509, 2, 548, 58, 509],⟨areaIndex (0,4,7),false,(582119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[510, 1, 15, 553, 510],⟨areaIndex (0,8,9),false,(629977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 22, 550, 61, 567, 42, 545],⟨areaIndex (1,2,7),true,(64039/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(64039/500000)⟩, ⟨areaIndex (0,8,9),false,(629977/1000000)⟩, ⟨areaIndex (0,4,7),false,(582119/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(3929/25000)⟩, ⟨areaIndex (1,7,8),true,(21919/200000)⟩, ⟨areaIndex (4,7,9),true,(102509/500000)⟩,
   ⟨areaIndex (3,7,9),true,(6207/40000)⟩, ⟨areaIndex (3,4,7),true,(63097/500000)⟩, ⟨areaIndex (3,8,9),true,(85229/500000)⟩,
   ⟨areaIndex (2,5,8),false,(289161/500000)⟩, ⟨areaIndex (1,2,5),true,(37437/100000)⟩, ⟨areaIndex (4,5,7),true,(359623/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[511, 37, 543, 0, 28, 20, 557],⟨areaIndex (0,7,8),true,(31079/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[509, 7, 23, 544, 22, 560, 50],⟨areaIndex (0,4,7),true,(362691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[510, 8, 24, 545, 567, 21, 47],⟨areaIndex (0,5,7),true,(162481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[511, 9, 25, 546, 544, 528, 6],⟨areaIndex (4,7,8),true,(25369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[511, 35, 60, 545, 547, 11, 16],⟨areaIndex (3,7,8),true,(66479/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[473, 528, 18, 56, 39, 24],⟨areaIndex (0,5,8),true,(70871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[474, 529, 19, 57, 16, 550],⟨areaIndex (1,5,8),true,(65999/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[475, 530, 20, 58, 54, 534],⟨areaIndex (4,5,8),true,(106529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[513, 19, 541, 38, 476, 535],⟨areaIndex (3,5,7),false,(654721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[18, 38, 539, 542, 57, 60],⟨areaIndex (2,3,7),true,(153323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 39, 6, 2, 549, 58, 0],⟨areaIndex (2,3,8),true,(220699/1000000)⟩⟩, .regular ⟨.polynomial 36,[541, 7],⟨areaIndex (0,2,4),true,(350663/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(350663/500000)⟩, ⟨areaIndex (2,3,8),true,(220699/1000000)⟩, ⟨areaIndex (2,3,7),true,(153323/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(654721/1000000)⟩, ⟨areaIndex (4,5,8),true,(106529/1000000)⟩, ⟨areaIndex (1,5,8),true,(65999/250000)⟩,
   ⟨areaIndex (0,5,8),true,(70871/500000)⟩, ⟨areaIndex (3,7,8),true,(66479/500000)⟩, ⟨areaIndex (4,7,8),true,(25369/250000)⟩,
   ⟨areaIndex (0,5,7),true,(162481/1000000)⟩, ⟨areaIndex (0,4,7),true,(362691/1000000)⟩, ⟨areaIndex (0,7,8),true,(31079/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 37,[8, 35],⟨areaIndex (0,4,9),true,(5711/8000)⟩⟩, .regular ⟨.polynomial 38,[543, 8],⟨areaIndex (2,3,5),true,(91601/125000)⟩⟩,
   .regular ⟨.polynomial 39,[544, 10],⟨areaIndex (2,4,5),true,(350663/500000)⟩⟩, .regular ⟨.polynomial 41,[572, 9, 538],⟨areaIndex (0,3,5),true,(163871/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 567, 534],⟨areaIndex (0,5,9),true,(348481/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 44, 47],⟨areaIndex (1,2,4),true,(206913/500000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 22, 548],⟨areaIndex (1,2,8),true,(330673/1000000)⟩⟩, .regular ⟨.polynomial 45,[46, 41, 24],⟨areaIndex (1,4,9),true,(455299/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 571, 59, 18, 532],⟨areaIndex (0,2,7),true,(114097/1000000)⟩⟩, .regular ⟨.polynomial 5,[589, 59, 9, 567, 531],⟨areaIndex (0,2,9),true,(97049/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[561, 553, 559, 7, 490],⟨areaIndex (2,4,9),true,(54169/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 553, 12, 556, 32],⟨areaIndex (2,3,7),true,(153333/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(153333/1000000)⟩, ⟨areaIndex (2,4,9),true,(54169/500000)⟩, ⟨areaIndex (0,2,9),true,(97049/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(114097/1000000)⟩, ⟨areaIndex (1,4,9),true,(455299/1000000)⟩, ⟨areaIndex (1,2,8),true,(330673/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(206913/500000)⟩, ⟨areaIndex (0,5,9),true,(348481/1000000)⟩, ⟨areaIndex (0,3,5),true,(163871/500000)⟩,
   ⟨areaIndex (2,4,5),true,(350663/500000)⟩, ⟨areaIndex (2,3,5),true,(91601/125000)⟩, ⟨areaIndex (0,4,9),true,(5711/8000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 49,[45, 548, 583, 4, 536],⟨areaIndex (1,3,4),true,(18639/100000)⟩⟩, .regular ⟨.polynomial 50,[580, 30, 12, 21, 27],⟨areaIndex (4,8,9),true,(157197/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[591, 12, 10, 36, 535],⟨areaIndex (0,2,5),true,(96371/500000)⟩⟩, .regular ⟨.polynomial 52,[0, 550, 11, 40, 495],⟨areaIndex (0,5,8),true,(141767/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 551, 41, 555, 496],⟨areaIndex (4,5,8),true,(10653/100000)⟩⟩, .regular ⟨.polynomial 12,[25, 7, 559, 16, 54, 580, 30],⟨areaIndex (2,4,7),true,(446/3125)⟩⟩,
   .regular ⟨.polynomial 14,[563, 56, 560, 574, 43, 573, 541],⟨areaIndex (5,7,8),true,(37917/250000)⟩⟩, .regular ⟨.polynomial 54,[52, 44, 572, 4, 586, 41, 536],⟨areaIndex (0,1,8),true,(212283/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 565, 39, 42, 575, 17, 500],⟨areaIndex (1,4,7),true,(14311/100000)⟩⟩, .regular ⟨.polynomial 56,[8, 46, 558, 43, 574, 19, 538],⟨areaIndex (1,3,8),true,(37637/200000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 557, 30, 20, 564, 561, 25],⟨areaIndex (2,4,8),true,(147061/1000000)⟩⟩, .regular ⟨.polynomial 19,[603, 42, 23, 578, 56, 11, 545],⟨areaIndex (0,3,7),true,(177857/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(177857/1000000)⟩, ⟨areaIndex (2,4,8),true,(147061/1000000)⟩, ⟨areaIndex (1,3,8),true,(37637/200000)⟩,
   ⟨areaIndex (1,4,7),true,(14311/100000)⟩, ⟨areaIndex (0,1,8),true,(212283/1000000)⟩, ⟨areaIndex (5,7,8),true,(37917/250000)⟩,
   ⟨areaIndex (2,4,7),true,(446/3125)⟩, ⟨areaIndex (4,5,8),true,(10653/100000)⟩, ⟨areaIndex (0,5,8),true,(141767/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(96371/500000)⟩, ⟨areaIndex (4,8,9),true,(157197/1000000)⟩, ⟨areaIndex (1,3,4),true,(18639/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 20,[13, 35, 23, 566, 14, 32, 552],⟨areaIndex (7,8,9),true,(13197/125000)⟩⟩, .regular ⟨.polynomial 57,[605, 42, 19, 588, 58, 566, 553],⟨areaIndex (1,7,9),true,(26819/250000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 593, 579],⟨areaIndex (0,1,4),true,(398283/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 38, 569],⟨areaIndex (0,2,8),true,(90623/250000)⟩⟩,
   .regular ⟨.polynomial 58,[597, 12, 563],⟨areaIndex (0,3,5),true,(327767/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 592, 47],⟨areaIndex (0,3,9),true,(26627/62500)⟩⟩,
   .regular ⟨.polynomial 61,[41, 593, 5],⟨areaIndex (0,8,9),true,(353971/1000000)⟩⟩, .regular ⟨.polynomial 26,[43, 586, 19],⟨areaIndex (1,2,3),true,(374411/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[587, 6, 50],⟨areaIndex (1,3,9),true,(355451/1000000)⟩⟩, .regular ⟨.polynomial 29,[550, 15, 578],⟨areaIndex (4,5,7),false,(645857/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[579, 576, 15],⟨areaIndex (2,5,8),true,(84417/250000)⟩⟩, .regular ⟨.polynomial 31,[570, 42, 16],⟨areaIndex (3,5,7),true,(188813/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(188813/500000)⟩, ⟨areaIndex (2,5,8),true,(84417/250000)⟩, ⟨areaIndex (4,5,7),false,(645857/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(355451/1000000)⟩, ⟨areaIndex (1,2,3),true,(374411/1000000)⟩, ⟨areaIndex (0,8,9),true,(353971/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(26627/62500)⟩, ⟨areaIndex (0,3,5),true,(327767/1000000)⟩, ⟨areaIndex (0,2,8),true,(90623/250000)⟩,
   ⟨areaIndex (0,1,4),true,(398283/1000000)⟩, ⟨areaIndex (1,7,9),true,(26819/250000)⟩, ⟨areaIndex (7,8,9),true,(13197/125000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 32,[19, 44, 17],⟨areaIndex (4,5,7),true,(179837/500000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(374411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[567, 591, 605, 18, 23, 0, 555],⟨areaIndex (2,5,8),false,(578307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[568, 592, 606, 19, 9, 6, 575],⟨areaIndex (3,8,9),true,(170497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[519, 582, 51, 31, 611, 591, 577],⟨areaIndex (3,4,7),true,(631/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[520, 583, 52, 32, 11, 590, 1],⟨areaIndex (3,7,9),true,(19401/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[521, 584, 53, 33, 41, 31, 28],⟨areaIndex (4,7,9),true,(102519/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[57, 51, 54, 610, 42, 0],⟨areaIndex (4,8,9),true,(157201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[568, 1, 607, 54, 568],⟨areaIndex (0,4,7),false,(582099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[569, 1, 14, 612, 569],⟨areaIndex (0,8,9),false,(39371/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 21, 609, 57, 626, 39, 604],⟨areaIndex (1,2,7),true,(16011/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[570, 35, 602, 0, 27, 19, 616],⟨areaIndex (0,7,8),true,(155467/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(155467/1000000)⟩, ⟨areaIndex (1,2,7),true,(16011/125000)⟩, ⟨areaIndex (0,8,9),false,(39371/62500)⟩,
   ⟨areaIndex (0,4,7),false,(582099/1000000)⟩, ⟨areaIndex (4,8,9),true,(157201/1000000)⟩, ⟨areaIndex (4,7,9),true,(102519/500000)⟩,
   ⟨areaIndex (3,7,9),true,(19401/125000)⟩, ⟨areaIndex (3,4,7),true,(631/5000)⟩, ⟨areaIndex (3,8,9),true,(170497/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(578307/1000000)⟩, ⟨areaIndex (1,2,5),true,(374411/1000000)⟩, ⟨areaIndex (4,5,7),true,(179837/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[568, 6, 22, 603, 21, 619, 47],⟨areaIndex (0,4,7),true,(5668/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[569, 7, 23, 604, 626, 20, 44],⟨areaIndex (0,5,7),true,(162529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[570, 8, 24, 605, 603, 587, 6],⟨areaIndex (4,7,8),true,(101481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[570, 34, 56, 604, 606, 10, 15],⟨areaIndex (3,7,8),true,(16621/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[532, 587, 17, 53, 37, 23],⟨areaIndex (0,5,8),true,(141787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[533, 588, 18, 54, 50, 592],⟨areaIndex (4,5,8),true,(53267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[571, 17, 599, 36, 634, 27, 631],⟨areaIndex (0,1,7),true,(25041/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[16, 36, 597, 600, 53, 56],⟨areaIndex (2,3,7),true,(153337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[22, 37, 5, 2, 607, 54, 0],⟨areaIndex (2,3,8),true,(220717/1000000)⟩⟩, .regular ⟨.polynomial 36,[599, 6],⟨areaIndex (0,2,4),true,(701331/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 33],⟨areaIndex (0,4,9),true,(713907/1000000)⟩⟩, .regular ⟨.polynomial 38,[601, 7],⟨areaIndex (2,3,5),true,(366409/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(366409/500000)⟩, ⟨areaIndex (0,4,9),true,(713907/1000000)⟩, ⟨areaIndex (0,2,4),true,(701331/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(220717/1000000)⟩, ⟨areaIndex (2,3,7),true,(153337/1000000)⟩, ⟨areaIndex (0,1,7),true,(25041/200000)⟩,
   ⟨areaIndex (4,5,8),true,(53267/500000)⟩, ⟨areaIndex (0,5,8),true,(141787/1000000)⟩, ⟨areaIndex (3,7,8),true,(16621/125000)⟩,
   ⟨areaIndex (4,7,8),true,(101481/1000000)⟩, ⟨areaIndex (0,5,7),true,(162529/1000000)⟩, ⟨areaIndex (0,4,7),true,(5668/15625)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 39,[602, 9],⟨areaIndex (2,4,5),true,(701331/1000000)⟩⟩, .regular ⟨.polynomial 41,[630, 8, 596],⟨areaIndex (0,3,5),true,(327787/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 625, 592],⟨areaIndex (0,5,9),true,(348529/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 42, 45],⟨areaIndex (1,2,4),true,(206959/500000)⟩⟩,
   .regular ⟨.polynomial 46,[599, 12, 45],⟨areaIndex (3,5,7),true,(94409/250000)⟩⟩, .regular ⟨.polynomial 4,[7, 628, 55, 16, 589],⟨areaIndex (0,2,7),true,(22821/200000)⟩⟩,
   .regular ⟨.polynomial 6,[617, 609, 615, 5, 546],⟨areaIndex (2,4,9),true,(108339/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 609, 10, 612, 28],⟨areaIndex (2,3,7),true,(76671/500000)⟩⟩,
   .regular ⟨.polynomial 50,[635, 25, 9, 17, 23],⟨areaIndex (4,8,9),true,(78609/500000)⟩⟩, .regular ⟨.polynomial 51,[646, 9, 7, 31, 590],⟨areaIndex (0,2,5),true,(96387/500000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 605, 8, 35, 550],⟨areaIndex (0,5,8),true,(70899/500000)⟩⟩, .regular ⟨.polynomial 53,[33, 6, 627, 616, 551],⟨areaIndex (1,5,7),true,(218031/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(218031/1000000)⟩, ⟨areaIndex (0,5,8),true,(70899/500000)⟩, ⟨areaIndex (0,2,5),true,(96387/500000)⟩,
   ⟨areaIndex (4,8,9),true,(78609/500000)⟩, ⟨areaIndex (2,3,7),true,(76671/500000)⟩, ⟨areaIndex (2,4,9),true,(108339/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(22821/200000)⟩, ⟨areaIndex (3,5,7),true,(94409/250000)⟩, ⟨areaIndex (1,2,4),true,(206959/500000)⟩,
   ⟨areaIndex (0,5,9),true,(348529/1000000)⟩, ⟨areaIndex (0,3,5),true,(327787/1000000)⟩, ⟨areaIndex (2,4,5),true,(701331/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 12,[21, 62, 614, 13, 49, 635, 26],⟨areaIndex (2,4,7),true,(71371/500000)⟩⟩, .regular ⟨.polynomial 14,[618, 51, 615, 629, 38, 628, 596],⟨areaIndex (5,7,8),true,(151683/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[47, 39, 627, 4, 641, 36, 591],⟨areaIndex (0,1,8),true,(212387/1000000)⟩⟩, .regular ⟨.polynomial 19,[655, 34, 17, 630, 48, 7, 597],⟨areaIndex (0,3,7),true,(35581/200000)⟩⟩,
   .regular ⟨.polynomial 57,[656, 33, 12, 639, 49, 617, 604],⟨areaIndex (1,7,9),true,(107311/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 640, 35],⟨areaIndex (0,3,9),true,(426113/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 633, 10],⟨areaIndex (1,2,3),true,(37443/100000)⟩⟩, .regular ⟨.polynomial 59,[634, 2, 37],⟨areaIndex (1,3,9),true,(355519/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[625, 622, 6],⟨areaIndex (2,5,8),true,(337683/1000000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (1,2,5),true,(37443/100000)⟩⟩,
   .regular ⟨.polynomial 62,[21],⟨areaIndex (2,3,4),false,(298669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[612, 636, 650, 8, 5, 3, 619],⟨areaIndex (3,8,9),true,(42629/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(42629/250000)⟩, ⟨areaIndex (2,3,4),false,(298669/1000000)⟩, ⟨areaIndex (1,2,5),true,(37443/100000)⟩,
   ⟨areaIndex (2,5,8),true,(337683/1000000)⟩, ⟨areaIndex (1,3,9),true,(355519/1000000)⟩, ⟨areaIndex (1,2,3),true,(37443/100000)⟩,
   ⟨areaIndex (0,3,9),true,(426113/1000000)⟩, ⟨areaIndex (1,7,9),true,(107311/1000000)⟩, ⟨areaIndex (0,3,7),true,(35581/200000)⟩,
   ⟨areaIndex (0,1,8),true,(212387/1000000)⟩, ⟨areaIndex (5,7,8),true,(151683/1000000)⟩, ⟨areaIndex (2,4,7),true,(71371/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[563, 626, 36, 18, 6, 633, 0],⟨areaIndex (3,7,9),true,(19403/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[564, 627, 37, 19, 26, 18, 16],⟨areaIndex (4,7,9),true,(25631/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[612, 621, 15, 655, 31, 641, 14],⟨areaIndex (1,7,8),true,(54807/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[42, 36, 39, 654, 28, 1],⟨areaIndex (4,8,9),true,(157219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[608, 3, 11, 643, 641, 625, 0],⟨areaIndex (4,7,8),true,(25371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[569, 624, 8, 32, 7, 645],⟨areaIndex (1,5,8),true,(264033/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(264033/1000000)⟩, ⟨areaIndex (4,7,8),true,(25371/250000)⟩, ⟨areaIndex (4,8,9),true,(157219/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(54807/500000)⟩, ⟨areaIndex (4,7,9),true,(25631/125000)⟩, ⟨areaIndex (3,7,9),true,(19403/125000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(713907/1000000)⟩, ⟨areaIndex (0,5,9),true,(348529/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(264033/1000000)⟩, ⟨areaIndex (1,7,8),true,(54807/500000)⟩,
   ⟨areaIndex (2,3,4),false,(298669/1000000)⟩, ⟨areaIndex (2,4,7),true,(71371/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(25371/250000)⟩]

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
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmppStage1
