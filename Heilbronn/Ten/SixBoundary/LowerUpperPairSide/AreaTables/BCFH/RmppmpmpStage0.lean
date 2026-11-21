module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7474/15625)), ((21139/200000),(201211/500000)), ((606759/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((606759/1000000),(881577/1000000)), ((641527/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((351993/1000000),(368623/500000)), ((145803/1000000),(21461/40000)), ((275163/1000000),(130777/200000)), ((500069/1000000),(219543/250000)), ((761263/1000000),(1)), ((119863/1000000),(66537/100000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(15702641789/25000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(943571413/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(393241/1000000)⟩, ⟨areaIndex (1,2,8),false,(85169730963/125000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(93360548881/125000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(493452411/781250000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(153904351629/1000000000000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(156813675337/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(131087702599/1000000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(17970459609/125000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(606759/1000000)⟩, ⟨areaIndex (0,2,3),true,(207434006141/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(20719254279/125000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (15702641789/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (943571413/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (393241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (85169730963/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (93360548881/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (493452411/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (153904351629/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (156813675337/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (131087702599/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (17970459609/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (606759/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (207434006141/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (20719254279/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 4 1 3 5 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 1 3 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 2 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 1 3 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 0 3 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (4,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,2,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 1 3 4 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 0 4 2 3 5 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 3 7 0 1 2 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,2,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 24, 16],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[57, 45, 54, 49, 15],⟨areaIndex (0,2,5),true,(130419/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[32, 25, 31, 27, 2],⟨areaIndex (2,3,7),true,(15693/125000)⟩⟩, .regular ⟨.polynomial 3,[30, 26, 29, 28, 3],⟨areaIndex (2,4,7),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 24, 32, 26, 7],⟨areaIndex (3,5,9),true,(93061/500000)⟩⟩, .regular ⟨.polynomial 5,[44, 23, 40, 29, 7],⟨areaIndex (1,5,8),true,(19839/100000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 24, 30, 28, 8],⟨areaIndex (4,5,8),true,(959/10000)⟩⟩, .regular ⟨.polynomial 7,[53, 0, 50, 31, 6],⟨areaIndex (0,5,8),true,(4137/40000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 51, 26, 62, 2, 53, 16],⟨areaIndex (1,3,8),true,(4119/31250)⟩⟩, .regular ⟨.polynomial 9,[44, 49, 28, 59, 43, 51, 18],⟨areaIndex (1,5,7),true,(140037/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 44, 6, 65, 57, 46, 17],⟨areaIndex (0,4,7),true,(2061/15625)⟩⟩, .regular ⟨.polynomial 11,[36, 2, 34, 46, 35, 45, 18],⟨areaIndex (5,7,8),true,(69553/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(69553/500000)⟩, ⟨areaIndex (0,4,7),true,(2061/15625)⟩, ⟨areaIndex (1,5,7),true,(140037/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(4119/31250)⟩, ⟨areaIndex (0,5,8),true,(4137/40000)⟩, ⟨areaIndex (4,5,8),true,(959/10000)⟩,
   ⟨areaIndex (1,5,8),true,(19839/100000)⟩, ⟨areaIndex (3,5,9),true,(93061/500000)⟩, ⟨areaIndex (2,4,7),true,(58263/500000)⟩,
   ⟨areaIndex (2,3,7),true,(15693/125000)⟩, ⟨areaIndex (0,2,5),true,(130419/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 8, 46, 60, 64, 43, 18],⟨areaIndex (0,3,7),true,(56321/500000)⟩⟩, .regular ⟨.polynomial 13,[58, 37, 34, 11, 56, 43, 14],⟨areaIndex (0,3,8),true,(33117/250000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 32, 57, 44, 60, 36, 24],⟨areaIndex (2,4,8),true,(6677/40000)⟩⟩, .regular ⟨.polynomial 15,[70, 8, 50, 58, 68, 36, 25],⟨areaIndex (1,4,8),true,(18953/200000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 4, 38, 39, 46, 31, 17],⟨areaIndex (3,7,8),true,(101709/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 9, 35],⟨areaIndex (0,3,5),true,(328893/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 58, 35],⟨areaIndex (0,3,9),true,(149321/500000)⟩⟩, .regular ⟨.polynomial 19,[62, 11, 12],⟨areaIndex (0,4,5),true,(11693/40000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 54, 17],⟨areaIndex (1,2,3),true,(38943/125000)⟩⟩, .regular ⟨.polynomial 21,[46, 44, 9],⟨areaIndex (2,5,8),true,(162553/500000)⟩⟩,
   .regular ⟨.polynomial 22,[40, 5, 10],⟨areaIndex (3,5,7),true,(66763/200000)⟩⟩, .regular ⟨.polynomial 23,[16, 38, 11],⟨areaIndex (4,5,7),true,(164003/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(164003/500000)⟩, ⟨areaIndex (3,5,7),true,(66763/200000)⟩, ⟨areaIndex (2,5,8),true,(162553/500000)⟩,
   ⟨areaIndex (1,2,3),true,(38943/125000)⟩, ⟨areaIndex (0,4,5),true,(11693/40000)⟩, ⟨areaIndex (0,3,9),true,(149321/500000)⟩,
   ⟨areaIndex (0,3,5),true,(328893/1000000)⟩, ⟨areaIndex (3,7,8),true,(101709/1000000)⟩, ⟨areaIndex (1,4,8),true,(18953/200000)⟩,
   ⟨areaIndex (2,4,8),true,(6677/40000)⟩, ⟨areaIndex (0,3,8),true,(33117/250000)⟩, ⟨areaIndex (0,3,7),true,(56321/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(38943/125000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(11693/40000)⟩⟩,
   .regular ⟨.polynomial 26,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[54],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[41, 24, 17, 75, 9, 56, 48],⟨areaIndex (3,7,9),true,(120181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[40, 52, 70, 76, 74, 60, 50],⟨areaIndex (3,4,7),true,(51243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[40, 48, 22, 16, 82, 64, 20],⟨areaIndex (1,7,8),true,(100079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[40, 2, 71, 18, 87, 10, 68],⟨areaIndex (1,2,7),true,(5941/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[40, 25, 24, 75, 87, 68, 67],⟨areaIndex (1,3,8),true,(219653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[41, 26, 25, 76, 82, 64, 63],⟨areaIndex (2,3,8),true,(224051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[42, 27, 26, 77, 21, 4, 11],⟨areaIndex (3,7,8),true,(32867/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[43, 28, 27, 78, 16, 55, 30],⟨areaIndex (3,8,9),true,(64789/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(64789/500000)⟩, ⟨areaIndex (3,7,8),true,(32867/250000)⟩, ⟨areaIndex (2,3,8),true,(224051/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(219653/1000000)⟩, ⟨areaIndex (1,2,7),true,(5941/50000)⟩, ⟨areaIndex (1,7,8),true,(100079/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(51243/500000)⟩, ⟨areaIndex (3,7,9),true,(120181/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(11693/40000)⟩, ⟨areaIndex (1,2,5),true,(38943/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[43, 33, 70, 4, 90, 84, 81],⟨areaIndex (0,4,7),true,(41957/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[44, 34, 71, 5, 88, 83, 23],⟨areaIndex (0,7,8),true,(62341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[45, 35, 72, 6, 22, 23, 59],⟨areaIndex (4,7,8),true,(4129/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[43, 62, 8, 7, 75, 70, 60],⟨areaIndex (3,4,7),true,(53143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[44, 63, 9, 8, 73, 68, 4],⟨areaIndex (3,7,9),true,(62383/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 18, 66, 38, 97, 96, 94],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 60, 20, 8, 98, 97, 95],⟨areaIndex (0,1,8),true,(15131/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[16, 61, 21, 9, 17, 25],⟨areaIndex (0,5,8),true,(73931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[17, 62, 22, 10, 51, 49],⟨areaIndex (1,2,8),false,(666977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[18, 63, 23, 11, 76, 46],⟨areaIndex (2,4,8),false,(432743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[19, 64, 24, 12, 19],⟨areaIndex (2,5,8),false,(589949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[48, 23, 72, 43, 95, 21],⟨areaIndex (0,2,7),true,(102647/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(102647/1000000)⟩, ⟨areaIndex (2,5,8),false,(589949/1000000)⟩, ⟨areaIndex (2,4,8),false,(432743/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(666977/1000000)⟩, ⟨areaIndex (0,5,8),true,(73931/500000)⟩, ⟨areaIndex (0,1,8),true,(15131/125000)⟩,
   ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (3,7,9),true,(62383/500000)⟩, ⟨areaIndex (3,4,7),true,(53143/500000)⟩,
   ⟨areaIndex (4,7,8),true,(4129/40000)⟩, ⟨areaIndex (0,7,8),true,(62341/500000)⟩, ⟨areaIndex (0,4,7),true,(41957/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 36, 71, 73, 75, 33],⟨areaIndex (2,4,7),true,(33929/250000)⟩⟩, .regular ⟨.polynomial 28,[72, 14],⟨areaIndex (2,3,5),true,(365659/500000)⟩⟩,
   .regular ⟨.polynomial 29,[73, 11],⟨areaIndex (2,4,5),true,(28123/40000)⟩⟩, .regular ⟨.polynomial 30,[3, 13, 74],⟨areaIndex (0,2,8),true,(320329/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[38, 8, 70],⟨areaIndex (0,3,5),true,(37333/100000)⟩⟩, .regular ⟨.polynomial 32,[87, 85, 12],⟨areaIndex (1,3,9),true,(155383/500000)⟩⟩,
   .regular ⟨.polynomial 33,[72, 19, 42],⟨areaIndex (3,5,7),true,(181787/500000)⟩⟩, .regular ⟨.polynomial 34,[103, 80, 29, 6, 56],⟨areaIndex (0,2,7),true,(109011/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 79, 22, 81, 9],⟨areaIndex (2,3,7),true,(30121/200000)⟩⟩, .regular ⟨.polynomial 3,[6, 80, 42, 82, 10],⟨areaIndex (2,4,7),true,(137147/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 78, 86, 80, 30],⟨areaIndex (3,5,9),true,(7829/31250)⟩⟩, .regular ⟨.polynomial 35,[107, 80, 102, 90, 13],⟨areaIndex (0,3,4),true,(155847/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(155847/1000000)⟩, ⟨areaIndex (3,5,9),true,(7829/31250)⟩, ⟨areaIndex (2,4,7),true,(137147/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(30121/200000)⟩, ⟨areaIndex (0,2,7),true,(109011/1000000)⟩, ⟨areaIndex (3,5,7),true,(181787/500000)⟩,
   ⟨areaIndex (1,3,9),true,(155383/500000)⟩, ⟨areaIndex (0,3,5),true,(37333/100000)⟩, ⟨areaIndex (0,2,8),true,(320329/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(28123/40000)⟩, ⟨areaIndex (2,3,5),true,(365659/500000)⟩, ⟨areaIndex (2,4,7),true,(33929/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[34, 78, 7, 38, 33],⟨areaIndex (0,5,8),true,(16379/100000)⟩⟩, .regular ⟨.polynomial 37,[36, 6, 96, 86, 34],⟨areaIndex (1,5,7),true,(189199/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 80, 40, 84, 35],⟨areaIndex (4,5,8),true,(4217/40000)⟩⟩, .regular ⟨.polynomial 11,[88, 30, 86, 98, 41, 97, 70],⟨areaIndex (5,7,8),true,(2454/15625)⟩⟩,
   .regular ⟨.polynomial 12,[119, 6, 98, 112, 22, 95, 70],⟨areaIndex (0,3,7),true,(59209/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 43, 86, 39, 108, 15, 66],⟨areaIndex (0,3,8),true,(165459/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[102, 91, 26, 41, 100, 15, 39],⟨areaIndex (1,4,7),true,(12531/100000)⟩⟩, .regular ⟨.polynomial 14,[115, 85, 110, 17, 15, 89, 77],⟨areaIndex (2,4,8),true,(43809/250000)⟩⟩,
   .regular ⟨.polynomial 15,[123, 5, 103, 111, 121, 89, 78],⟨areaIndex (1,4,8),true,(48309/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 31, 92],⟨areaIndex (0,2,8),true,(326693/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 9, 88],⟨areaIndex (0,3,5),true,(422249/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 111, 30],⟨areaIndex (0,3,9),true,(42023/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(42023/125000)⟩, ⟨areaIndex (0,3,5),true,(422249/1000000)⟩, ⟨areaIndex (0,2,8),true,(326693/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(48309/500000)⟩, ⟨areaIndex (2,4,8),true,(43809/250000)⟩, ⟨areaIndex (1,4,7),true,(12531/100000)⟩,
   ⟨areaIndex (0,3,8),true,(165459/1000000)⟩, ⟨areaIndex (0,3,7),true,(59209/500000)⟩, ⟨areaIndex (5,7,8),true,(2454/15625)⟩,
   ⟨areaIndex (4,5,8),true,(4217/40000)⟩, ⟨areaIndex (1,5,7),true,(189199/1000000)⟩, ⟨areaIndex (0,5,8),true,(16379/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[115, 11, 9],⟨areaIndex (0,4,5),true,(72443/200000)⟩⟩, .regular ⟨.polynomial 20,[41, 107, 16],⟨areaIndex (1,2,3),true,(14497/40000)⟩⟩,
   .regular ⟨.polynomial 21,[99, 97, 10],⟨areaIndex (2,5,8),true,(21441/62500)⟩⟩, .regular ⟨.polynomial 22,[93, 40, 11],⟨areaIndex (3,5,7),true,(95381/250000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 37, 12],⟨areaIndex (4,5,7),true,(182853/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(14497/40000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(72443/200000)⟩⟩, .regular ⟨.polynomial 27,[28],⟨areaIndex (2,3,4),false,(11877/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[93, 22, 43, 24, 8, 108, 100],⟨areaIndex (3,7,9),true,(8177/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[90, 0, 121, 16, 137, 7, 118],⟨areaIndex (1,2,7),true,(3901/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[90, 19, 21, 125, 137, 118, 117],⟨areaIndex (1,3,8),true,(109877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[91, 20, 22, 126, 41, 16, 21],⟨areaIndex (1,7,8),true,(58359/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(58359/500000)⟩, ⟨areaIndex (1,3,8),true,(109877/500000)⟩, ⟨areaIndex (1,2,7),true,(3901/31250)⟩,
   ⟨areaIndex (3,7,9),true,(8177/62500)⟩, ⟨areaIndex (2,3,4),false,(11877/40000)⟩, ⟨areaIndex (0,2,5),true,(72443/200000)⟩,
   ⟨areaIndex (1,2,5),true,(14497/40000)⟩, ⟨areaIndex (4,5,7),true,(182853/500000)⟩, ⟨areaIndex (3,5,7),true,(95381/250000)⟩,
   ⟨areaIndex (2,5,8),true,(21441/62500)⟩, ⟨areaIndex (1,2,3),true,(14497/40000)⟩, ⟨areaIndex (0,4,5),true,(72443/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[92, 21, 23, 127, 133, 115, 34],⟨areaIndex (2,3,8),true,(232163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[93, 22, 24, 128, 20, 45, 9],⟨areaIndex (3,7,8),true,(35231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[94, 23, 25, 129, 14, 106, 27],⟨areaIndex (3,8,9),true,(144923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[94, 30, 121, 5, 141, 135, 27],⟨areaIndex (0,4,7),true,(218421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[95, 31, 122, 6, 45, 18, 22],⟨areaIndex (0,7,8),true,(156593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[96, 32, 123, 7, 20, 21, 110],⟨areaIndex (4,7,8),true,(20961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[45, 113, 6, 8, 126, 121, 111],⟨areaIndex (3,4,7),true,(107207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[46, 114, 7, 9, 37, 119, 4],⟨areaIndex (3,7,9),true,(66541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[65, 110, 17, 7, 148, 147, 145],⟨areaIndex (0,1,8),true,(122597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[66, 111, 18, 8, 14, 22],⟨areaIndex (0,5,8),true,(196847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[67, 112, 19, 9, 101, 99],⟨areaIndex (1,2,8),false,(166339/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[68, 113, 20, 10, 126, 96],⟨areaIndex (2,4,8),false,(412953/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(412953/1000000)⟩, ⟨areaIndex (1,2,8),false,(166339/250000)⟩, ⟨areaIndex (0,5,8),true,(196847/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(122597/1000000)⟩, ⟨areaIndex (3,7,9),true,(66541/500000)⟩, ⟨areaIndex (3,4,7),true,(107207/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(20961/200000)⟩, ⟨areaIndex (0,7,8),true,(156593/1000000)⟩, ⟨areaIndex (0,4,7),true,(218421/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(144923/1000000)⟩, ⟨areaIndex (3,7,8),true,(35231/250000)⟩, ⟨areaIndex (2,3,8),true,(232163/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[69, 114, 21, 11, 69],⟨areaIndex (2,5,8),false,(581837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[98, 20, 122, 39, 145, 18],⟨areaIndex (0,2,7),true,(60179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 34, 121, 123, 47, 30],⟨areaIndex (2,4,7),true,(140387/1000000)⟩⟩, .regular ⟨.polynomial 28,[122, 13],⟨areaIndex (2,3,5),true,(370387/500000)⟩⟩,
   .regular ⟨.polynomial 29,[123, 10],⟨areaIndex (2,4,5),true,(140931/200000)⟩⟩, .regular ⟨.polynomial 30,[3, 12, 124],⟨areaIndex (0,2,8),true,(369951/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 8, 120],⟨areaIndex (0,3,5),true,(227653/500000)⟩⟩, .regular ⟨.polynomial 32,[137, 135, 11],⟨areaIndex (1,3,9),true,(159541/500000)⟩⟩,
   .regular ⟨.polynomial 33,[122, 18, 40],⟨areaIndex (3,5,7),true,(19549/50000)⟩⟩, .regular ⟨.polynomial 34,[153, 130, 26, 6, 106],⟨areaIndex (0,2,7),true,(121689/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 129, 21, 131, 9],⟨areaIndex (2,3,7),true,(19439/125000)⟩⟩, .regular ⟨.polynomial 3,[6, 130, 39, 132, 10],⟨areaIndex (2,4,7),true,(879/6250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(879/6250)⟩, ⟨areaIndex (2,3,7),true,(19439/125000)⟩, ⟨areaIndex (0,2,7),true,(121689/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(19549/50000)⟩, ⟨areaIndex (1,3,9),true,(159541/500000)⟩, ⟨areaIndex (0,3,5),true,(227653/500000)⟩,
   ⟨areaIndex (0,2,8),true,(369951/1000000)⟩, ⟨areaIndex (2,4,5),true,(140931/200000)⟩, ⟨areaIndex (2,3,5),true,(370387/500000)⟩,
   ⟨areaIndex (2,4,7),true,(140387/1000000)⟩, ⟨areaIndex (0,2,7),true,(60179/500000)⟩, ⟨areaIndex (2,5,8),false,(581837/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 4,[8, 128, 136, 130, 28],⟨areaIndex (3,5,9),true,(130573/500000)⟩⟩, .regular ⟨.polynomial 35,[157, 130, 152, 140, 13],⟨areaIndex (0,3,4),true,(40829/250000)⟩⟩,
   .regular ⟨.polynomial 36,[31, 128, 7, 35, 83],⟨areaIndex (0,5,8),true,(209351/1000000)⟩⟩, .regular ⟨.polynomial 37,[33, 6, 146, 136, 84],⟨areaIndex (1,5,7),true,(110273/500000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 130, 37, 134, 85],⟨areaIndex (4,5,8),true,(107427/1000000)⟩⟩, .regular ⟨.polynomial 11,[138, 30, 136, 148, 38, 147, 120],⟨areaIndex (5,7,8),true,(6379/40000)⟩⟩,
   .regular ⟨.polynomial 12,[169, 6, 148, 162, 72, 145, 120],⟨areaIndex (0,3,7),true,(119189/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 40, 136, 36, 158, 15, 116],⟨areaIndex (0,3,8),true,(179909/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[152, 141, 25, 38, 150, 15, 89],⟨areaIndex (1,4,7),true,(65901/500000)⟩⟩, .regular ⟨.polynomial 14,[165, 135, 160, 17, 15, 139, 127],⟨areaIndex (2,4,8),true,(90739/500000)⟩⟩,
   .regular ⟨.polynomial 15,[173, 5, 153, 161, 171, 139, 128],⟨areaIndex (1,4,8),true,(6063/62500)⟩⟩, .regular ⟨.polynomial 39,[13, 30, 142],⟨areaIndex (0,2,8),true,(185641/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(185641/500000)⟩, ⟨areaIndex (1,4,8),true,(6063/62500)⟩, ⟨areaIndex (2,4,8),true,(90739/500000)⟩,
   ⟨areaIndex (1,4,7),true,(65901/500000)⟩, ⟨areaIndex (0,3,8),true,(179909/1000000)⟩, ⟨areaIndex (0,3,7),true,(119189/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(6379/40000)⟩, ⟨areaIndex (4,5,8),true,(107427/1000000)⟩, ⟨areaIndex (1,5,7),true,(110273/500000)⟩,
   ⟨areaIndex (0,5,8),true,(209351/1000000)⟩, ⟨areaIndex (0,3,4),true,(40829/250000)⟩, ⟨areaIndex (3,5,9),true,(130573/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[4, 9, 138],⟨areaIndex (0,3,5),true,(24113/50000)⟩⟩, .regular ⟨.polynomial 18,[6, 161, 29],⟨areaIndex (0,3,9),true,(345271/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[165, 11, 9],⟨areaIndex (0,4,5),true,(204889/500000)⟩⟩, .regular ⟨.polynomial 20,[41, 157, 16],⟨areaIndex (1,2,3),true,(11667/31250)⟩⟩,
   .regular ⟨.polynomial 21,[149, 147, 10],⟨areaIndex (2,5,8),true,(13819/40000)⟩⟩, .regular ⟨.polynomial 22,[143, 39, 11],⟨areaIndex (3,5,7),true,(393399/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 36, 12],⟨areaIndex (4,5,7),true,(371707/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(11667/31250)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(204889/500000)⟩⟩, .regular ⟨.polynomial 27,[28],⟨areaIndex (2,3,4),false,(59069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[143, 22, 42, 24, 8, 158, 150],⟨areaIndex (3,7,9),true,(26649/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[140, 0, 171, 16, 187, 7, 168],⟨areaIndex (1,2,7),true,(63061/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(63061/500000)⟩, ⟨areaIndex (3,7,9),true,(26649/200000)⟩, ⟨areaIndex (2,3,4),false,(59069/200000)⟩,
   ⟨areaIndex (0,2,5),true,(204889/500000)⟩, ⟨areaIndex (1,2,5),true,(11667/31250)⟩, ⟨areaIndex (4,5,7),true,(371707/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(393399/1000000)⟩, ⟨areaIndex (2,5,8),true,(13819/40000)⟩, ⟨areaIndex (1,2,3),true,(11667/31250)⟩,
   ⟨areaIndex (0,4,5),true,(204889/500000)⟩, ⟨areaIndex (0,3,9),true,(345271/1000000)⟩, ⟨areaIndex (0,3,5),true,(24113/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[140, 19, 21, 175, 145, 144],⟨areaIndex (0,2,8),false,(149371/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[141, 20, 22, 176, 188, 169, 168],⟨areaIndex (1,3,8),true,(3434/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[142, 21, 23, 177, 92, 17, 22],⟨areaIndex (1,7,8),true,(123653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[143, 22, 24, 178, 184, 166, 35],⟨areaIndex (2,3,8),true,(234061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[144, 23, 25, 179, 21, 45, 10],⟨areaIndex (3,7,8),true,(2237/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[145, 24, 26, 180, 15, 157, 28],⟨areaIndex (3,8,9),true,(148081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[145, 31, 172, 6, 45, 18, 22],⟨areaIndex (0,7,8),true,(166337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[146, 32, 173, 7, 20, 21, 160],⟨areaIndex (4,7,8),true,(52877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[45, 163, 5, 8, 176, 171, 161],⟨areaIndex (3,4,7),true,(53753/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[46, 164, 6, 9, 37, 169, 3],⟨areaIndex (3,7,9),true,(135041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[115, 160, 17, 6, 198, 197, 195],⟨areaIndex (0,1,8),true,(24561/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[116, 161, 18, 7, 14, 22],⟨areaIndex (0,5,8),true,(225709/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(225709/1000000)⟩, ⟨areaIndex (0,1,8),true,(24561/200000)⟩, ⟨areaIndex (3,7,9),true,(135041/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(53753/500000)⟩, ⟨areaIndex (4,7,8),true,(52877/500000)⟩, ⟨areaIndex (0,7,8),true,(166337/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(148081/1000000)⟩, ⟨areaIndex (3,7,8),true,(2237/15625)⟩, ⟨areaIndex (2,3,8),true,(234061/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(123653/1000000)⟩, ⟨areaIndex (1,3,8),true,(3434/15625)⟩, ⟨areaIndex (0,2,8),false,(149371/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[117, 162, 19, 8, 151, 149],⟨areaIndex (1,2,8),false,(332569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[118, 163, 20, 9, 176, 146],⟨areaIndex (2,4,8),false,(205143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[119, 164, 21, 10, 119],⟨areaIndex (2,5,8),false,(579939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[148, 20, 172, 39, 195, 18],⟨areaIndex (0,2,7),true,(129381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 34, 171, 173, 47, 30],⟨areaIndex (2,4,7),true,(142101/1000000)⟩⟩, .regular ⟨.polynomial 28,[172, 12],⟨areaIndex (2,3,5),true,(371509/500000)⟩⟩,
   .regular ⟨.polynomial 29,[173, 10],⟨areaIndex (2,4,5),true,(176401/250000)⟩⟩, .regular ⟨.polynomial 30,[3, 12, 174],⟨areaIndex (0,2,8),true,(194359/500000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 8, 170],⟨areaIndex (0,3,5),true,(249309/500000)⟩⟩, .regular ⟨.polynomial 32,[187, 185, 11],⟨areaIndex (1,3,9),true,(321041/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[172, 17, 40],⟨areaIndex (3,5,7),true,(395643/1000000)⟩⟩, .regular ⟨.polynomial 34,[203, 180, 26, 6, 156],⟨areaIndex (0,2,7),true,(6503/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(6503/50000)⟩, ⟨areaIndex (3,5,7),true,(395643/1000000)⟩, ⟨areaIndex (1,3,9),true,(321041/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(249309/500000)⟩, ⟨areaIndex (0,2,8),true,(194359/500000)⟩, ⟨areaIndex (2,4,5),true,(176401/250000)⟩,
   ⟨areaIndex (2,3,5),true,(371509/500000)⟩, ⟨areaIndex (2,4,7),true,(142101/1000000)⟩, ⟨areaIndex (0,2,7),true,(129381/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(579939/1000000)⟩, ⟨areaIndex (2,4,8),false,(205143/500000)⟩, ⟨areaIndex (1,2,8),false,(332569/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[6, 179, 20, 181, 9],⟨areaIndex (2,3,7),true,(78343/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 180, 39, 182, 10],⟨areaIndex (2,4,7),true,(142253/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 178, 186, 180, 28],⟨areaIndex (3,5,9),true,(1053/4000)⟩⟩, .regular ⟨.polynomial 35,[207, 180, 202, 190, 13],⟨areaIndex (0,3,4),true,(164377/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[31, 178, 7, 35, 133],⟨areaIndex (0,5,8),true,(231939/1000000)⟩⟩, .regular ⟨.polynomial 37,[33, 6, 196, 186, 134],⟨areaIndex (1,5,7),true,(56793/250000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 180, 37, 184, 135],⟨areaIndex (4,5,8),true,(107773/1000000)⟩⟩, .regular ⟨.polynomial 40,[13, 206, 181, 211, 38, 3, 171],⟨areaIndex (2,3,8),true,(58743/250000)⟩⟩,
   .regular ⟨.polynomial 11,[189, 30, 187, 199, 39, 198, 171],⟨areaIndex (5,7,8),true,(79901/500000)⟩⟩, .regular ⟨.polynomial 12,[220, 7, 199, 213, 123, 196, 171],⟨areaIndex (0,3,7),true,(23909/200000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 41, 187, 37, 209, 16, 167],⟨areaIndex (0,3,8),true,(46507/250000)⟩⟩, .regular ⟨.polynomial 38,[203, 192, 26, 39, 201, 16, 140],⟨areaIndex (1,4,7),true,(133313/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(133313/1000000)⟩, ⟨areaIndex (0,3,8),true,(46507/250000)⟩, ⟨areaIndex (0,3,7),true,(23909/200000)⟩,
   ⟨areaIndex (5,7,8),true,(79901/500000)⟩, ⟨areaIndex (2,3,8),true,(58743/250000)⟩, ⟨areaIndex (4,5,8),true,(107773/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(56793/250000)⟩, ⟨areaIndex (0,5,8),true,(231939/1000000)⟩, ⟨areaIndex (0,3,4),true,(164377/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(1053/4000)⟩, ⟨areaIndex (2,4,7),true,(142253/1000000)⟩, ⟨areaIndex (2,3,7),true,(78343/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[216, 186, 211, 18, 16, 190, 178],⟨areaIndex (2,4,8),true,(91849/500000)⟩⟩, .regular ⟨.polynomial 15,[224, 6, 204, 212, 222, 190, 179],⟨areaIndex (1,4,8),true,(3883/40000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 31, 193],⟨areaIndex (0,2,8),true,(389397/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 10, 189],⟨areaIndex (0,3,5),true,(510967/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 212, 30],⟨areaIndex (0,3,9),true,(173793/500000)⟩⟩, .regular ⟨.polynomial 19,[216, 12, 10],⟨areaIndex (0,4,5),true,(54089/125000)⟩⟩,
   .regular ⟨.polynomial 20,[42, 208, 17],⟨areaIndex (1,2,3),true,(5872/15625)⟩⟩, .regular ⟨.polynomial 21,[200, 198, 10],⟨areaIndex (2,5,8),true,(172901/500000)⟩⟩,
   .regular ⟨.polynomial 22,[194, 39, 11],⟨areaIndex (3,5,7),true,(39597/100000)⟩⟩, .regular ⟨.polynomial 23,[14, 37, 12],⟨areaIndex (4,5,7),true,(373329/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(5872/15625)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(54089/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(54089/125000)⟩, ⟨areaIndex (1,2,5),true,(5872/15625)⟩, ⟨areaIndex (4,5,7),true,(373329/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(39597/100000)⟩, ⟨areaIndex (2,5,8),true,(172901/500000)⟩, ⟨areaIndex (1,2,3),true,(5872/15625)⟩,
   ⟨areaIndex (0,4,5),true,(54089/125000)⟩, ⟨areaIndex (0,3,9),true,(173793/500000)⟩, ⟨areaIndex (0,3,5),true,(510967/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(389397/1000000)⟩, ⟨areaIndex (1,4,8),true,(3883/40000)⟩, ⟨areaIndex (2,4,8),true,(91849/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[29],⟨areaIndex (2,3,4),false,(73599/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[48, 204, 42, 25, 21, 212, 202],⟨areaIndex (3,4,7),true,(2151/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[192, 200, 21, 15, 2, 155],⟨areaIndex (2,5,8),false,(286867/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[192, 41, 223, 17, 239, 8, 220],⟨areaIndex (1,2,7),true,(126413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[192, 21, 23, 227, 197, 196],⟨areaIndex (0,2,8),false,(373231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[193, 22, 24, 228, 240, 221, 220],⟨areaIndex (1,3,8),true,(219779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[194, 23, 25, 229, 144, 18, 24],⟨areaIndex (1,7,8),true,(25159/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[195, 24, 26, 230, 21, 5, 10],⟨areaIndex (3,7,8),true,(28757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[196, 25, 27, 231, 15, 208, 29],⟨areaIndex (3,8,9),true,(148767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[196, 32, 223, 5, 46, 18, 22],⟨areaIndex (0,7,8),true,(85023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[197, 33, 224, 6, 20, 21, 211],⟨areaIndex (4,7,8),true,(53037/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[46, 214, 4, 7, 227, 222, 212],⟨areaIndex (3,4,7),true,(107593/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(107593/1000000)⟩, ⟨areaIndex (4,7,8),true,(53037/500000)⟩, ⟨areaIndex (0,7,8),true,(85023/500000)⟩,
   ⟨areaIndex (3,8,9),true,(148767/1000000)⟩, ⟨areaIndex (3,7,8),true,(28757/200000)⟩, ⟨areaIndex (1,7,8),true,(25159/200000)⟩,
   ⟨areaIndex (1,3,8),true,(219779/1000000)⟩, ⟨areaIndex (0,2,8),false,(373231/500000)⟩, ⟨areaIndex (1,2,7),true,(126413/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(286867/500000)⟩, ⟨areaIndex (3,4,7),true,(2151/20000)⟩, ⟨areaIndex (2,3,4),false,(73599/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[47, 215, 5, 8, 38, 220, 3],⟨areaIndex (3,7,9),true,(135483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[166, 211, 17, 29, 249, 248, 246],⟨areaIndex (0,1,8),true,(61417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[167, 212, 18, 30, 14, 22],⟨areaIndex (0,5,8),true,(239179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[168, 213, 19, 31, 202, 200],⟨areaIndex (1,2,8),false,(665109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[169, 214, 20, 32, 227, 197],⟨areaIndex (2,4,8),false,(16397/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[198, 19, 222, 39, 245, 17],⟨areaIndex (0,2,7),true,(133831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 33, 221, 223, 47, 29],⟨areaIndex (2,4,7),true,(18019/125000)⟩⟩, .regular ⟨.polynomial 28,[222, 11],⟨areaIndex (2,3,5),true,(148727/200000)⟩⟩,
   .regular ⟨.polynomial 29,[223, 9],⟨areaIndex (2,4,5),true,(176481/250000)⟩⟩, .regular ⟨.polynomial 30,[3, 11, 224],⟨areaIndex (0,2,8),true,(396877/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[35, 7, 220],⟨areaIndex (0,3,5),true,(518207/1000000)⟩⟩, .regular ⟨.polynomial 32,[237, 235, 10],⟨areaIndex (1,3,9),true,(321483/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(321483/1000000)⟩, ⟨areaIndex (0,3,5),true,(518207/1000000)⟩, ⟨areaIndex (0,2,8),true,(396877/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(176481/250000)⟩, ⟨areaIndex (2,3,5),true,(148727/200000)⟩, ⟨areaIndex (2,4,7),true,(18019/125000)⟩,
   ⟨areaIndex (0,2,7),true,(133831/1000000)⟩, ⟨areaIndex (2,4,8),false,(16397/40000)⟩, ⟨areaIndex (1,2,8),false,(665109/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(239179/1000000)⟩, ⟨areaIndex (0,1,8),true,(61417/500000)⟩, ⟨areaIndex (3,7,9),true,(135483/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[222, 16, 39],⟨areaIndex (3,5,7),true,(396587/1000000)⟩⟩, .regular ⟨.polynomial 34,[253, 230, 25, 6, 206],⟨areaIndex (0,2,7),true,(33691/250000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 229, 42, 231, 23],⟨areaIndex (2,3,7),true,(39657/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 230, 38, 232, 24],⟨areaIndex (2,4,7),true,(36051/250000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 228, 236, 230, 27],⟨areaIndex (3,5,9),true,(264293/1000000)⟩⟩, .regular ⟨.polynomial 35,[257, 230, 252, 240, 12],⟨areaIndex (0,3,4),true,(82261/500000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 228, 7, 34, 183],⟨areaIndex (0,5,8),true,(241939/1000000)⟩⟩, .regular ⟨.polynomial 37,[32, 6, 246, 236, 184],⟨areaIndex (1,5,7),true,(114319/500000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 230, 36, 234, 185],⟨areaIndex (4,5,8),true,(107839/1000000)⟩⟩, .regular ⟨.polynomial 40,[13, 256, 231, 261, 37, 3, 221],⟨areaIndex (2,3,8),true,(11759/50000)⟩⟩,
   .regular ⟨.polynomial 11,[239, 28, 237, 249, 38, 248, 221],⟨areaIndex (5,7,8),true,(79923/500000)⟩⟩, .regular ⟨.polynomial 12,[270, 7, 249, 263, 173, 246, 221],⟨areaIndex (0,3,7),true,(4799/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(4799/40000)⟩, ⟨areaIndex (5,7,8),true,(79923/500000)⟩, ⟨areaIndex (2,3,8),true,(11759/50000)⟩,
   ⟨areaIndex (4,5,8),true,(107839/1000000)⟩, ⟨areaIndex (1,5,7),true,(114319/500000)⟩, ⟨areaIndex (0,5,8),true,(241939/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(82261/500000)⟩, ⟨areaIndex (3,5,9),true,(264293/1000000)⟩, ⟨areaIndex (2,4,7),true,(36051/250000)⟩,
   ⟨areaIndex (2,3,7),true,(39657/250000)⟩, ⟨areaIndex (0,2,7),true,(33691/250000)⟩, ⟨areaIndex (3,5,7),true,(396587/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 13,[6, 40, 237, 36, 259, 16, 217],⟨areaIndex (0,3,8),true,(18863/100000)⟩⟩, .regular ⟨.polynomial 38,[253, 242, 25, 38, 251, 16, 190],⟨areaIndex (1,4,7),true,(66837/500000)⟩⟩,
   .regular ⟨.polynomial 14,[266, 236, 261, 18, 16, 240, 228],⟨areaIndex (2,4,8),true,(92313/500000)⟩⟩, .regular ⟨.polynomial 15,[274, 6, 254, 262, 272, 240, 229],⟨areaIndex (1,4,8),true,(1517/15625)⟩⟩,
   .regular ⟨.polynomial 39,[14, 30, 243],⟨areaIndex (0,2,8),true,(39781/100000)⟩⟩, .regular ⟨.polynomial 17,[4, 10, 239],⟨areaIndex (0,3,5),true,(523569/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 262, 29],⟨areaIndex (0,3,9),true,(174229/500000)⟩⟩, .regular ⟨.polynomial 19,[266, 12, 10],⟨areaIndex (0,4,5),true,(221389/500000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 258, 17],⟨areaIndex (1,2,3),true,(378041/1000000)⟩⟩, .regular ⟨.polynomial 21,[250, 248, 10],⟨areaIndex (2,5,8),true,(172923/500000)⟩⟩,
   .regular ⟨.polynomial 22,[244, 38, 11],⟨areaIndex (3,5,7),true,(396631/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(378041/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(378041/1000000)⟩, ⟨areaIndex (3,5,7),true,(396631/1000000)⟩, ⟨areaIndex (2,5,8),true,(172923/500000)⟩,
   ⟨areaIndex (1,2,3),true,(378041/1000000)⟩, ⟨areaIndex (0,4,5),true,(221389/500000)⟩, ⟨areaIndex (0,3,9),true,(174229/500000)⟩,
   ⟨areaIndex (0,3,5),true,(523569/1000000)⟩, ⟨areaIndex (0,2,8),true,(39781/100000)⟩, ⟨areaIndex (1,4,8),true,(1517/15625)⟩,
   ⟨areaIndex (2,4,8),true,(92313/500000)⟩, ⟨areaIndex (1,4,7),true,(66837/500000)⟩, ⟨areaIndex (0,3,8),true,(18863/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(221389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[44, 252, 39, 23, 19, 260, 250],⟨areaIndex (3,4,7),true,(53851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[240, 248, 19, 13, 1, 203],⟨areaIndex (2,5,8),false,(142497/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[240, 38, 271, 15, 287, 6, 268],⟨areaIndex (1,2,7),true,(126677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[240, 19, 21, 275, 245, 244],⟨areaIndex (0,2,8),false,(746387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[241, 20, 22, 276, 288, 269, 268],⟨areaIndex (1,3,8),true,(10989/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[242, 21, 23, 277, 192, 16, 22],⟨areaIndex (1,7,8),true,(126499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[243, 22, 24, 278, 19, 5, 8],⟨areaIndex (3,7,8),true,(72019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[244, 23, 25, 279, 13, 256, 27],⟨areaIndex (3,8,9),true,(29807/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[244, 30, 271, 5, 43, 16, 20],⟨areaIndex (0,7,8),true,(42923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[245, 31, 272, 6, 18, 19, 259],⟨areaIndex (4,7,8),true,(26553/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[43, 262, 4, 7, 35, 267, 2],⟨areaIndex (3,7,9),true,(6781/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(6781/50000)⟩, ⟨areaIndex (4,7,8),true,(26553/250000)⟩, ⟨areaIndex (0,7,8),true,(42923/250000)⟩,
   ⟨areaIndex (3,8,9),true,(29807/200000)⟩, ⟨areaIndex (3,7,8),true,(72019/500000)⟩, ⟨areaIndex (1,7,8),true,(126499/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(10989/50000)⟩, ⟨areaIndex (0,2,8),false,(746387/1000000)⟩, ⟨areaIndex (1,2,7),true,(126677/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(142497/250000)⟩, ⟨areaIndex (3,4,7),true,(53851/500000)⟩, ⟨areaIndex (0,2,5),true,(221389/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[213, 258, 14, 26, 296, 295, 293],⟨areaIndex (0,1,8),true,(122837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[214, 259, 15, 27, 12, 19],⟨areaIndex (0,5,8),true,(245041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[215, 260, 16, 28, 273, 243],⟨areaIndex (2,4,8),false,(409877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[12, 28, 266, 268, 14, 22],⟨areaIndex (0,2,7),true,(137151/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[267, 8],⟨areaIndex (2,3,5),true,(46493/62500)⟩⟩, .regular ⟨.polynomial 29,[268, 6],⟨areaIndex (2,4,5),true,(353031/500000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 8, 269],⟨areaIndex (0,2,8),true,(401843/1000000)⟩⟩, .regular ⟨.polynomial 31,[30, 5, 265],⟨areaIndex (0,3,5),true,(526671/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[282, 280, 8],⟨areaIndex (1,3,9),true,(16081/50000)⟩⟩, .regular ⟨.polynomial 41,[20, 272, 2, 274, 18],⟨areaIndex (0,2,7),true,(137809/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 273, 36, 275, 19],⟨areaIndex (2,3,7),true,(79873/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 274, 32, 276, 20],⟨areaIndex (2,4,7),true,(5813/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(5813/40000)⟩, ⟨areaIndex (2,3,7),true,(79873/500000)⟩, ⟨areaIndex (0,2,7),true,(137809/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(16081/50000)⟩, ⟨areaIndex (0,3,5),true,(526671/1000000)⟩, ⟨areaIndex (0,2,8),true,(401843/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(353031/500000)⟩, ⟨areaIndex (2,3,5),true,(46493/62500)⟩, ⟨areaIndex (0,2,7),true,(137151/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(409877/1000000)⟩, ⟨areaIndex (0,5,8),true,(245041/1000000)⟩, ⟨areaIndex (0,1,8),true,(122837/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 35,[300, 273, 295, 283, 9],⟨areaIndex (0,3,4),true,(164541/1000000)⟩⟩, .regular ⟨.polynomial 36,[24, 271, 5, 27, 226],⟨areaIndex (0,5,8),true,(15389/62500)⟩⟩,
   .regular ⟨.polynomial 6,[8, 272, 28, 276, 227],⟨areaIndex (4,5,8),true,(53929/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 298, 273, 303, 29, 2, 263],⟨areaIndex (2,3,8),true,(58807/250000)⟩⟩,
   .regular ⟨.polynomial 11,[281, 22, 279, 291, 30, 290, 263],⟨areaIndex (5,7,8),true,(39963/250000)⟩⟩, .regular ⟨.polynomial 12,[312, 5, 291, 305, 215, 288, 263],⟨areaIndex (0,3,7),true,(120223/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 32, 279, 29, 301, 13, 259],⟨areaIndex (0,3,8),true,(94867/500000)⟩⟩, .regular ⟨.polynomial 38,[295, 284, 29, 31, 293, 13, 232],⟨areaIndex (1,4,7),true,(66999/500000)⟩⟩,
   .regular ⟨.polynomial 14,[308, 278, 303, 15, 13, 282, 270],⟨areaIndex (2,4,8),true,(185177/1000000)⟩⟩, .regular ⟨.polynomial 15,[316, 6, 296, 304, 314, 282, 271],⟨areaIndex (1,4,8),true,(24273/250000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 24, 285],⟨areaIndex (0,2,8),true,(402501/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 9, 281],⟨areaIndex (0,3,5),true,(264479/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(264479/500000)⟩, ⟨areaIndex (0,2,8),true,(402501/1000000)⟩, ⟨areaIndex (1,4,8),true,(24273/250000)⟩,
   ⟨areaIndex (2,4,8),true,(185177/1000000)⟩, ⟨areaIndex (1,4,7),true,(66999/500000)⟩, ⟨areaIndex (0,3,8),true,(94867/500000)⟩,
   ⟨areaIndex (0,3,7),true,(120223/1000000)⟩, ⟨areaIndex (5,7,8),true,(39963/250000)⟩, ⟨areaIndex (2,3,8),true,(58807/250000)⟩,
   ⟨areaIndex (4,5,8),true,(53929/500000)⟩, ⟨areaIndex (0,5,8),true,(15389/62500)⟩, ⟨areaIndex (0,3,4),true,(164541/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[307, 10, 9],⟨areaIndex (0,4,5),true,(223541/500000)⟩⟩, .regular ⟨.polynomial 20,[33, 299, 14],⟨areaIndex (1,2,3),true,(379423/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[291, 289, 9],⟨areaIndex (2,5,8),true,(86463/250000)⟩⟩, .regular ⟨.polynomial 22,[285, 31, 10],⟨areaIndex (3,5,7),true,(39689/100000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(379423/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(223541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[37, 293, 32, 20, 17, 301, 291],⟨areaIndex (3,4,7),true,(53881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[281, 289, 17, 12, 1, 244],⟨areaIndex (2,5,8),false,(142099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[281, 32, 312, 14, 328, 6, 309],⟨areaIndex (1,2,7),true,(3171/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[281, 18, 19, 316, 286, 285],⟨areaIndex (0,2,8),false,(149273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[282, 19, 20, 317, 16, 3, 6],⟨areaIndex (3,7,8),true,(36037/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[282, 24, 309, 2, 34, 12, 16],⟨areaIndex (0,7,8),true,(8627/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(8627/50000)⟩, ⟨areaIndex (3,7,8),true,(36037/250000)⟩, ⟨areaIndex (0,2,8),false,(149273/200000)⟩,
   ⟨areaIndex (1,2,7),true,(3171/25000)⟩, ⟨areaIndex (2,5,8),false,(142099/250000)⟩, ⟨areaIndex (3,4,7),true,(53881/500000)⟩,
   ⟨areaIndex (0,2,5),true,(223541/500000)⟩, ⟨areaIndex (1,2,5),true,(379423/1000000)⟩, ⟨areaIndex (3,5,7),true,(39689/100000)⟩,
   ⟨areaIndex (2,5,8),true,(86463/250000)⟩, ⟨areaIndex (1,2,3),true,(379423/1000000)⟩, ⟨areaIndex (0,4,5),true,(223541/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[283, 25, 310, 3, 14, 15, 297],⟨areaIndex (4,7,8),true,(53147/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[283, 25, 17, 4, 28, 305, 297],⟨areaIndex (3,7,9),true,(135821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[251, 296, 11, 22, 334, 333, 331],⟨areaIndex (0,1,8),true,(61419/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[252, 297, 12, 23, 9, 15],⟨areaIndex (0,5,8),true,(247541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[253, 298, 13, 24, 311, 281],⟨areaIndex (2,4,8),false,(40987/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 24, 304, 306, 11, 18],⟨areaIndex (0,2,7),true,(139007/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[305, 7],⟨areaIndex (2,3,5),true,(371999/500000)⟩⟩, .regular ⟨.polynomial 29,[306, 6],⟨areaIndex (2,4,5),true,(22067/31250)⟩⟩,
   .regular ⟨.polynomial 30,[2, 8, 307],⟨areaIndex (0,2,8),true,(404547/1000000)⟩⟩, .regular ⟨.polynomial 31,[26, 5, 303],⟨areaIndex (0,3,5),true,(21211/40000)⟩⟩,
   .regular ⟨.polynomial 32,[320, 318, 8],⟨areaIndex (1,3,9),true,(321821/1000000)⟩⟩, .regular ⟨.polynomial 33,[305, 12, 30],⟨areaIndex (3,5,7),true,(397/1000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(397/1000)⟩, ⟨areaIndex (1,3,9),true,(321821/1000000)⟩, ⟨areaIndex (0,3,5),true,(21211/40000)⟩,
   ⟨areaIndex (0,2,8),true,(404547/1000000)⟩, ⟨areaIndex (2,4,5),true,(22067/31250)⟩, ⟨areaIndex (2,3,5),true,(371999/500000)⟩,
   ⟨areaIndex (0,2,7),true,(139007/1000000)⟩, ⟨areaIndex (2,4,8),false,(40987/100000)⟩, ⟨areaIndex (0,5,8),true,(247541/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(61419/500000)⟩, ⟨areaIndex (3,7,9),true,(135821/1000000)⟩, ⟨areaIndex (4,7,8),true,(53147/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 41,[18, 311, 3, 313, 16],⟨areaIndex (0,2,7),true,(69671/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 312, 33, 314, 17],⟨areaIndex (2,3,7),true,(160219/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 313, 29, 315, 18],⟨areaIndex (2,4,7),true,(36459/250000)⟩⟩, .regular ⟨.polynomial 35,[339, 312, 334, 322, 10],⟨areaIndex (0,3,4),true,(2571/15625)⟩⟩,
   .regular ⟨.polynomial 36,[22, 310, 6, 25, 265],⟨areaIndex (0,5,8),true,(248043/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 311, 26, 315, 266],⟨areaIndex (4,5,8),true,(107867/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[319, 60, 317, 329, 27, 328, 301],⟨areaIndex (5,7,8),true,(159853/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 28, 316, 25, 338, 12, 296],⟨areaIndex (0,3,8),true,(95101/500000)⟩⟩,
   .regular ⟨.polynomial 38,[332, 321, 25, 27, 330, 12, 269],⟨areaIndex (1,4,7),true,(33549/250000)⟩⟩, .regular ⟨.polynomial 14,[345, 315, 340, 14, 12, 319, 307],⟨areaIndex (2,4,8),true,(92737/500000)⟩⟩,
   .regular ⟨.polynomial 42,[354, 10, 28, 332, 351, 8, 303],⟨areaIndex (0,3,7),true,(120379/1000000)⟩⟩, .regular ⟨.polynomial 15,[354, 5, 334, 342, 352, 320, 309],⟨areaIndex (1,4,8),true,(48547/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(48547/500000)⟩, ⟨areaIndex (0,3,7),true,(120379/1000000)⟩, ⟨areaIndex (2,4,8),true,(92737/500000)⟩,
   ⟨areaIndex (1,4,7),true,(33549/250000)⟩, ⟨areaIndex (0,3,8),true,(95101/500000)⟩, ⟨areaIndex (5,7,8),true,(159853/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(107867/1000000)⟩, ⟨areaIndex (0,5,8),true,(248043/1000000)⟩, ⟨areaIndex (0,3,4),true,(2571/15625)⟩,
   ⟨areaIndex (2,4,7),true,(36459/250000)⟩, ⟨areaIndex (2,3,7),true,(160219/1000000)⟩, ⟨areaIndex (0,2,7),true,(69671/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[11, 1, 10],⟨areaIndex (0,2,3),true,(20997/50000)⟩⟩, .regular ⟨.polynomial 39,[12, 25, 324],⟨areaIndex (0,2,8),true,(202441/500000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 9, 320],⟨areaIndex (0,3,5),true,(106249/200000)⟩⟩, .regular ⟨.polynomial 19,[346, 10, 9],⟨areaIndex (0,4,5),true,(44891/100000)⟩⟩,
   .regular ⟨.polynomial 20,[31, 338, 14],⟨areaIndex (1,2,3),true,(380059/1000000)⟩⟩, .regular ⟨.polynomial 21,[330, 328, 10],⟨areaIndex (2,5,8),true,(345853/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[324, 31, 11],⟨areaIndex (3,5,7),true,(397001/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(380059/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(44891/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[35, 332, 33, 20, 17, 340, 330],⟨areaIndex (3,4,7),true,(107791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[320, 328, 17, 14, 1, 283],⟨areaIndex (2,5,8),false,(567721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[320, 33, 351, 12, 367, 6, 348],⟨areaIndex (1,2,7),true,(25383/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(25383/200000)⟩, ⟨areaIndex (2,5,8),false,(567721/1000000)⟩, ⟨areaIndex (3,4,7),true,(107791/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(44891/100000)⟩, ⟨areaIndex (1,2,5),true,(380059/1000000)⟩, ⟨areaIndex (3,5,7),true,(397001/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(345853/1000000)⟩, ⟨areaIndex (1,2,3),true,(380059/1000000)⟩, ⟨areaIndex (0,4,5),true,(44891/100000)⟩,
   ⟨areaIndex (0,3,5),true,(106249/200000)⟩, ⟨areaIndex (0,2,8),true,(202441/500000)⟩, ⟨areaIndex (0,2,3),true,(20997/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[320, 18, 19, 355, 325, 324],⟨areaIndex (0,2,8),false,(149271/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[321, 19, 20, 356, 12, 344, 30],⟨areaIndex (2,3,8),true,(235321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[322, 20, 21, 357, 15, 4, 7],⟨areaIndex (3,7,8),true,(28841/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[322, 25, 349, 3, 36, 13, 19],⟨areaIndex (0,7,8),true,(21619/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[323, 26, 350, 4, 16, 18, 337],⟨areaIndex (4,7,8),true,(106337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[323, 26, 20, 5, 30, 345, 337],⟨areaIndex (3,7,9),true,(136009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[291, 336, 12, 4, 9, 15],⟨areaIndex (0,5,8),true,(248601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[292, 337, 13, 5, 350, 320],⟨areaIndex (2,4,8),false,(409869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 25, 343, 345, 11, 18],⟨areaIndex (0,2,7),true,(69931/500000)⟩⟩, .regular ⟨.polynomial 28,[344, 6],⟨areaIndex (2,3,5),true,(148811/200000)⟩⟩,
   .regular ⟨.polynomial 29,[345, 5],⟨areaIndex (2,4,5),true,(706187/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 7, 346],⟨areaIndex (0,2,8),true,(202907/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(202907/500000)⟩, ⟨areaIndex (2,4,5),true,(706187/1000000)⟩, ⟨areaIndex (2,3,5),true,(148811/200000)⟩,
   ⟨areaIndex (0,2,7),true,(69931/500000)⟩, ⟨areaIndex (2,4,8),false,(409869/1000000)⟩, ⟨areaIndex (0,5,8),true,(248601/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(136009/1000000)⟩, ⟨areaIndex (4,7,8),true,(106337/1000000)⟩, ⟨areaIndex (0,7,8),true,(21619/125000)⟩,
   ⟨areaIndex (3,7,8),true,(28841/200000)⟩, ⟨areaIndex (2,3,8),true,(235321/1000000)⟩, ⟨areaIndex (0,2,8),false,(149271/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[28, 5, 342],⟨areaIndex (0,3,5),true,(531803/1000000)⟩⟩, .regular ⟨.polynomial 32,[359, 357, 7],⟨areaIndex (1,3,9),true,(322009/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[344, 11, 31],⟨areaIndex (3,5,7),true,(198529/500000)⟩⟩, .regular ⟨.polynomial 41,[18, 350, 3, 352, 16],⟨areaIndex (0,2,7),true,(70007/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 351, 14, 353, 17],⟨areaIndex (2,3,7),true,(80217/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 352, 31, 354, 18],⟨areaIndex (2,4,7),true,(29213/200000)⟩⟩,
   .regular ⟨.polynomial 35,[378, 351, 373, 361, 10],⟨areaIndex (0,3,4),true,(32909/200000)⟩⟩, .regular ⟨.polynomial 36,[22, 349, 6, 25, 304],⟨areaIndex (0,5,8),true,(248813/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 350, 26, 354, 305],⟨areaIndex (4,5,8),true,(107871/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 27, 354, 24, 376, 11, 334],⟨areaIndex (0,3,8),true,(95201/500000)⟩⟩,
   .regular ⟨.polynomial 38,[370, 359, 24, 26, 368, 11, 307],⟨areaIndex (1,4,7),true,(8393/62500)⟩⟩, .regular ⟨.polynomial 14,[383, 353, 378, 13, 11, 357, 345],⟨areaIndex (2,4,8),true,(92807/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(92807/500000)⟩, ⟨areaIndex (1,4,7),true,(8393/62500)⟩, ⟨areaIndex (0,3,8),true,(95201/500000)⟩,
   ⟨areaIndex (4,5,8),true,(107871/1000000)⟩, ⟨areaIndex (0,5,8),true,(248813/1000000)⟩, ⟨areaIndex (0,3,4),true,(32909/200000)⟩,
   ⟨areaIndex (2,4,7),true,(29213/200000)⟩, ⟨areaIndex (2,3,7),true,(80217/500000)⟩, ⟨areaIndex (0,2,7),true,(70007/500000)⟩,
   ⟨areaIndex (3,5,7),true,(198529/500000)⟩, ⟨areaIndex (1,3,9),true,(322009/1000000)⟩, ⟨areaIndex (0,3,5),true,(531803/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 42,[392, 9, 27, 370, 389, 7, 341],⟨areaIndex (0,3,7),true,(12063/100000)⟩⟩, .regular ⟨.polynomial 43,[9, 0, 8],⟨areaIndex (0,2,3),true,(210539/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 22, 361],⟨areaIndex (0,2,8),true,(202983/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 7, 357],⟨areaIndex (0,3,5),true,(106443/200000)⟩⟩,
   .regular ⟨.polynomial 19,[383, 8, 7],⟨areaIndex (0,4,5),true,(112421/250000)⟩⟩, .regular ⟨.polynomial 20,[29, 375, 12],⟨areaIndex (1,2,3),true,(380349/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[0],⟨areaIndex (1,2,5),true,(380349/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (0,2,5),true,(112421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[31, 367, 28, 16, 13, 375, 365],⟨areaIndex (3,4,7),true,(53903/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[355, 363, 13, 11, 1, 318],⟨areaIndex (2,5,8),false,(567433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[355, 28, 386, 9, 402, 4, 383],⟨areaIndex (1,2,7),true,(2539/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[355, 14, 15, 390, 360, 359],⟨areaIndex (0,2,8),false,(746351/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(746351/1000000)⟩, ⟨areaIndex (1,2,7),true,(2539/20000)⟩, ⟨areaIndex (2,5,8),false,(567433/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(53903/500000)⟩, ⟨areaIndex (0,2,5),true,(112421/250000)⟩, ⟨areaIndex (1,2,5),true,(380349/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(380349/1000000)⟩, ⟨areaIndex (0,4,5),true,(112421/250000)⟩, ⟨areaIndex (0,3,5),true,(106443/200000)⟩,
   ⟨areaIndex (0,2,8),true,(202983/500000)⟩, ⟨areaIndex (0,2,3),true,(210539/500000)⟩, ⟨areaIndex (0,3,7),true,(12063/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[356, 15, 16, 391, 10, 379, 26],⟨areaIndex (2,3,8),true,(235487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[357, 16, 17, 392, 12, 4, 22],⟨areaIndex (3,7,8),true,(72129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[357, 21, 384, 3, 71, 11, 16],⟨areaIndex (0,7,8),true,(173137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[358, 22, 385, 4, 51, 15, 372],⟨areaIndex (4,7,8),true,(106357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[358, 22, 17, 5, 26, 380, 372],⟨areaIndex (3,7,9),true,(8507/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[326, 371, 47, 4, 9, 13],⟨areaIndex (0,5,8),true,(4981/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 59, 377, 379, 10, 15],⟨areaIndex (0,2,7),true,(140237/1000000)⟩⟩, .regular ⟨.polynomial 28,[378, 5],⟨areaIndex (2,3,5),true,(186027/250000)⟩⟩,
   .regular ⟨.polynomial 29,[379, 4],⟨areaIndex (2,4,5),true,(706207/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 6, 380],⟨areaIndex (0,2,8),true,(203187/500000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 4, 376],⟨areaIndex (0,3,5),true,(133113/250000)⟩⟩, .regular ⟨.polynomial 32,[393, 391, 6],⟨areaIndex (1,3,9),true,(5033/15625)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(5033/15625)⟩, ⟨areaIndex (0,3,5),true,(133113/250000)⟩, ⟨areaIndex (0,2,8),true,(203187/500000)⟩,
   ⟨areaIndex (2,4,5),true,(706207/1000000)⟩, ⟨areaIndex (2,3,5),true,(186027/250000)⟩, ⟨areaIndex (0,2,7),true,(140237/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4981/20000)⟩, ⟨areaIndex (3,7,9),true,(8507/62500)⟩, ⟨areaIndex (4,7,8),true,(106357/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(173137/1000000)⟩, ⟨areaIndex (3,7,8),true,(72129/500000)⟩, ⟨areaIndex (2,3,8),true,(235487/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 33,[378, 10, 65],⟨areaIndex (3,5,7),true,(397111/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 384, 3, 386, 15],⟨areaIndex (0,2,7),true,(8769/62500)⟩⟩,
   .regular ⟨.polynomial 2,[6, 385, 13, 387, 16],⟨areaIndex (2,3,7),true,(160551/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 386, 27, 388, 17],⟨areaIndex (2,4,7),true,(29233/200000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 382, 5, 58, 337],⟨areaIndex (0,5,8),true,(12457/50000)⟩⟩, .regular ⟨.polynomial 6,[8, 383, 59, 387, 338],⟨areaIndex (4,5,8),true,(107873/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[35, 60, 387, 22, 409, 10, 367],⟨areaIndex (0,3,8),true,(190489/1000000)⟩⟩, .regular ⟨.polynomial 38,[403, 392, 22, 24, 401, 10, 340],⟨areaIndex (1,4,7),true,(134331/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[416, 386, 411, 12, 10, 390, 378],⟨areaIndex (2,4,8),true,(185679/1000000)⟩⟩, .regular ⟨.polynomial 42,[425, 8, 25, 403, 422, 6, 374],⟨areaIndex (0,3,7),true,(15093/125000)⟩⟩,
   .regular ⟨.polynomial 15,[425, 4, 405, 413, 423, 391, 380],⟨areaIndex (1,4,8),true,(19419/200000)⟩⟩, .regular ⟨.polynomial 43,[9, 1, 8],⟨areaIndex (0,2,3),true,(421599/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(421599/1000000)⟩, ⟨areaIndex (1,4,8),true,(19419/200000)⟩, ⟨areaIndex (0,3,7),true,(15093/125000)⟩,
   ⟨areaIndex (2,4,8),true,(185679/1000000)⟩, ⟨areaIndex (1,4,7),true,(134331/1000000)⟩, ⟨areaIndex (0,3,8),true,(190489/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(107873/1000000)⟩, ⟨areaIndex (0,5,8),true,(12457/50000)⟩, ⟨areaIndex (2,4,7),true,(29233/200000)⟩,
   ⟨areaIndex (2,3,7),true,(160551/1000000)⟩, ⟨areaIndex (0,2,7),true,(8769/62500)⟩, ⟨areaIndex (3,5,7),true,(397111/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[10, 21, 395],⟨areaIndex (0,2,8),true,(406441/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 8, 391],⟨areaIndex (0,3,5),true,(532629/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[417, 9, 8],⟨areaIndex (0,4,5),true,(450013/1000000)⟩⟩, .regular ⟨.polynomial 20,[28, 409, 12],⟨areaIndex (1,2,3),true,(380501/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (0,2,5),true,(450013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[29, 400, 26, 15, 46, 408, 398],⟨areaIndex (3,4,7),true,(26953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[388, 396, 13, 11, 1, 351],⟨areaIndex (2,5,8),false,(141827/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[388, 26, 419, 9, 435, 3, 416],⟨areaIndex (1,2,7),true,(15871/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[388, 14, 15, 423, 8, 411, 24],⟨areaIndex (2,3,8),true,(235567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[389, 15, 16, 424, 11, 3, 20],⟨areaIndex (3,7,8),true,(28857/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[389, 19, 416, 2, 103, 9, 15],⟨areaIndex (0,7,8),true,(173219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[390, 20, 417, 3, 12, 14, 404],⟨areaIndex (4,7,8),true,(53183/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(53183/500000)⟩, ⟨areaIndex (0,7,8),true,(173219/1000000)⟩, ⟨areaIndex (3,7,8),true,(28857/200000)⟩,
   ⟨areaIndex (2,3,8),true,(235567/1000000)⟩, ⟨areaIndex (1,2,7),true,(15871/125000)⟩, ⟨areaIndex (2,5,8),false,(141827/250000)⟩,
   ⟨areaIndex (3,4,7),true,(26953/250000)⟩, ⟨areaIndex (0,2,5),true,(450013/1000000)⟩, ⟨areaIndex (1,2,3),true,(380501/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(450013/1000000)⟩, ⟨areaIndex (0,3,5),true,(532629/1000000)⟩, ⟨areaIndex (0,2,8),true,(406441/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[390, 20, 16, 4, 24, 412, 404],⟨areaIndex (3,7,9),true,(136161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[358, 403, 79, 4, 8, 11],⟨areaIndex (0,5,8),true,(124621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 91, 409, 411, 9, 13],⟨areaIndex (0,2,7),true,(351/2500)⟩⟩, .regular ⟨.polynomial 28,[410, 5],⟨areaIndex (2,3,5),true,(148827/200000)⟩⟩,
   .regular ⟨.polynomial 29,[411, 4],⟨areaIndex (2,4,5),true,(88277/125000)⟩⟩, .regular ⟨.polynomial 30,[2, 6, 412],⟨areaIndex (0,2,8),true,(406619/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[23, 4, 408],⟨areaIndex (0,3,5),true,(532731/1000000)⟩⟩, .regular ⟨.polynomial 32,[425, 423, 6],⟨areaIndex (1,3,9),true,(322161/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[410, 10, 97],⟨areaIndex (3,5,7),true,(198569/500000)⟩⟩, .regular ⟨.polynomial 41,[16, 416, 3, 418, 14],⟨areaIndex (0,2,7),true,(140429/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 417, 13, 419, 15],⟨areaIndex (2,3,7),true,(40151/250000)⟩⟩, .regular ⟨.polynomial 36,[18, 413, 4, 89, 368],⟨areaIndex (0,5,8),true,(779/3125)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(779/3125)⟩, ⟨areaIndex (2,3,7),true,(40151/250000)⟩, ⟨areaIndex (0,2,7),true,(140429/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(198569/500000)⟩, ⟨areaIndex (1,3,9),true,(322161/1000000)⟩, ⟨areaIndex (0,3,5),true,(532731/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(406619/1000000)⟩, ⟨areaIndex (2,4,5),true,(88277/125000)⟩, ⟨areaIndex (2,3,5),true,(148827/200000)⟩,
   ⟨areaIndex (0,2,7),true,(351/2500)⟩, ⟨areaIndex (0,5,8),true,(124621/500000)⟩, ⟨areaIndex (3,7,9),true,(136161/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 6,[7, 414, 90, 418, 369],⟨areaIndex (4,5,8),true,(53937/500000)⟩⟩, .regular ⟨.polynomial 13,[66, 91, 418, 20, 440, 9, 398],⟨areaIndex (0,3,8),true,(95263/500000)⟩⟩,
   .regular ⟨.polynomial 42,[454, 5, 21, 432, 451, 3, 403],⟨areaIndex (0,3,7),true,(120793/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 0, 4],⟨areaIndex (0,2,3),true,(210913/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 4, 418],⟨areaIndex (0,3,5),true,(266403/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 441, 16],⟨areaIndex (0,3,9),true,(174977/500000)⟩⟩,
   .regular ⟨.polynomial 19,[445, 6, 5],⟨areaIndex (0,4,5),true,(225077/500000)⟩⟩, .regular ⟨.polynomial 20,[23, 437, 8],⟨areaIndex (1,2,3),true,(95143/250000)⟩⟩,
   .regular ⟨.polynomial 24,[0],⟨areaIndex (1,2,5),true,(95143/250000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (0,2,5),true,(225077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[415, 21, 446, 7, 462, 2, 443],⟨areaIndex (1,2,7),true,(1984/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[415, 10, 11, 450, 7, 438, 19],⟨areaIndex (2,3,8),true,(117801/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(117801/500000)⟩, ⟨areaIndex (1,2,7),true,(1984/15625)⟩, ⟨areaIndex (0,2,5),true,(225077/500000)⟩,
   ⟨areaIndex (1,2,5),true,(95143/250000)⟩, ⟨areaIndex (1,2,3),true,(95143/250000)⟩, ⟨areaIndex (0,4,5),true,(225077/500000)⟩,
   ⟨areaIndex (0,3,9),true,(174977/500000)⟩, ⟨areaIndex (0,3,5),true,(266403/500000)⟩, ⟨areaIndex (0,2,3),true,(210913/500000)⟩,
   ⟨areaIndex (0,3,7),true,(120793/1000000)⟩, ⟨areaIndex (0,3,8),true,(95263/500000)⟩, ⟨areaIndex (4,5,8),true,(53937/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[381, 426, 102, 0, 2, 7],⟨areaIndex (0,5,8),true,(62331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[382, 427, 103, 1, 4, 444],⟨areaIndex (1,5,8),true,(69551/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(69551/250000)⟩, ⟨areaIndex (0,5,8),true,(62331/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(266403/500000)⟩, ⟨areaIndex (0,3,9),true,(174977/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(62331/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(1984/15625)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(322161/1000000)⟩, ⟨areaIndex (1,5,8),true,(69551/250000)⟩,
   ⟨areaIndex (2,4,5),true,(88277/125000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(53937/500000)⟩]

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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpmpStage0
