module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmppmStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(79696023583/100000000000)⟩, ⟨areaIndex (2,5,8),false,(15702641789/25000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(943571413/1000000000)⟩, ⟨areaIndex (1,5,9),false,(19292625643/20000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(321610436309/500000000000)⟩, ⟨areaIndex (0,2,3),false,(107029540391/125000000000)⟩,
   ⟨areaIndex (0,1,9),false,(138400649087/250000000000)⟩, ⟨areaIndex (0,1,4),false,(493452411/781250000)⟩, ⟨areaIndex (0,1,3),false,(40677489013/62500000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(153904351629/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(156813675337/250000000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(131087702599/1000000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(17970459609/125000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(606759/1000000)⟩, ⟨areaIndex (0,2,3),true,(207434006141/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(20719254279/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (79696023583/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (19292625643/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (321610436309/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (107029540391/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (138400649087/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (40677489013/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (131087702599/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (17970459609/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (20719254279/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 4 1 3 5 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 1 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 0 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 1 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,8)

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

def relation30 : Relation := .fan (0,1,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,3,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (3,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 0 3 7 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 1 3 7 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 7 9 0 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,2,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 0 1 7 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,1,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,2,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,5,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 8 1 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,5,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 8 0 1 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,5,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 7 0 2 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,2,3) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 8 0 2 3 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,5,7,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 28, 19],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[57, 47, 55, 50, 17],⟨areaIndex (0,2,5),true,(130419/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 39, 53, 41, 6],⟨areaIndex (0,1,3),true,(208319/1000000)⟩⟩, .regular ⟨.polynomial 2,[57, 40, 54, 42, 20],⟨areaIndex (1,5,9),true,(77189/250000)⟩⟩,
   .regular ⟨.polynomial 3,[43, 40, 42, 0, 10],⟨areaIndex (1,5,7),true,(123659/1000000)⟩⟩, .regular ⟨.polynomial 4,[39, 32, 38, 34, 6],⟨areaIndex (2,3,7),true,(15693/125000)⟩⟩,
   .regular ⟨.polynomial 5,[37, 33, 36, 35, 7],⟨areaIndex (2,4,7),true,(58263/500000)⟩⟩, .regular ⟨.polynomial 6,[50, 28, 46, 35, 10],⟨areaIndex (1,5,8),true,(19839/100000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 29, 36, 33, 11],⟨areaIndex (4,5,8),true,(959/10000)⟩⟩, .regular ⟨.polynomial 8,[57, 0, 54, 37, 8],⟨areaIndex (0,5,8),true,(4137/40000)⟩⟩,
   .regular ⟨.polynomial 9,[49, 55, 31, 65, 2, 57, 21],⟨areaIndex (1,3,8),true,(4119/31250)⟩⟩, .regular ⟨.polynomial 10,[40, 0, 38, 50, 39, 49, 20],⟨areaIndex (5,7,8),true,(69553/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(69553/500000)⟩, ⟨areaIndex (1,3,8),true,(4119/31250)⟩, ⟨areaIndex (0,5,8),true,(4137/40000)⟩,
   ⟨areaIndex (4,5,8),true,(959/10000)⟩, ⟨areaIndex (1,5,8),true,(19839/100000)⟩, ⟨areaIndex (2,4,7),true,(58263/500000)⟩,
   ⟨areaIndex (2,3,7),true,(15693/125000)⟩, ⟨areaIndex (1,5,7),true,(123659/1000000)⟩, ⟨areaIndex (1,5,9),true,(77189/250000)⟩,
   ⟨areaIndex (0,1,3),true,(208319/1000000)⟩, ⟨areaIndex (0,2,5),true,(130419/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[9, 5, 50, 61, 65, 47, 20],⟨areaIndex (0,3,7),true,(118209/1000000)⟩⟩, .regular ⟨.polynomial 12,[60, 41, 36, 11, 58, 47, 15],⟨areaIndex (0,3,8),true,(33117/250000)⟩⟩,
   .regular ⟨.polynomial 13,[54, 43, 38, 57, 52, 45, 17],⟨areaIndex (1,4,7),true,(48693/500000)⟩⟩, .regular ⟨.polynomial 14,[64, 36, 60, 49, 63, 40, 27],⟨areaIndex (2,4,8),true,(6677/40000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 37, 61, 50, 64, 41, 15],⟨areaIndex (0,3,5),true,(36039/125000)⟩⟩, .regular ⟨.polynomial 15,[14, 8, 56, 62, 71, 40, 29],⟨areaIndex (1,4,8),true,(24701/250000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 6, 43, 45, 52, 36, 20],⟨areaIndex (3,7,8),true,(101709/1000000)⟩⟩, .regular ⟨.polynomial 17,[58, 63, 2, 55, 73, 39, 36],⟨areaIndex (5,7,9),true,(36029/250000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 10, 41],⟨areaIndex (0,3,5),true,(328893/1000000)⟩⟩, .regular ⟨.polynomial 19,[66, 11, 12],⟨areaIndex (0,4,5),true,(11693/40000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 60, 16],⟨areaIndex (1,2,3),true,(38943/125000)⟩⟩, .regular ⟨.polynomial 21,[52, 50, 11],⟨areaIndex (2,5,8),true,(162553/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(162553/500000)⟩, ⟨areaIndex (1,2,3),true,(38943/125000)⟩, ⟨areaIndex (0,4,5),true,(11693/40000)⟩,
   ⟨areaIndex (0,3,5),true,(328893/1000000)⟩, ⟨areaIndex (5,7,9),true,(36029/250000)⟩, ⟨areaIndex (3,7,8),true,(101709/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(24701/250000)⟩, ⟨areaIndex (0,3,5),true,(36039/125000)⟩, ⟨areaIndex (2,4,8),true,(6677/40000)⟩,
   ⟨areaIndex (1,4,7),true,(48693/500000)⟩, ⟨areaIndex (0,3,8),true,(33117/250000)⟩, ⟨areaIndex (0,3,7),true,(118209/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[45, 5, 12],⟨areaIndex (3,5,7),true,(66763/200000)⟩⟩, .regular ⟨.polynomial 23,[16, 43, 13],⟨areaIndex (4,5,7),true,(164003/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(38943/125000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(11693/40000)⟩⟩,
   .regular ⟨.polynomial 26,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[60],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[45, 66, 74, 83, 77, 70, 52],⟨areaIndex (3,4,7),true,(28321/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[43, 52, 21, 17, 84, 69, 26],⟨areaIndex (1,7,8),true,(48807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[43, 23, 22, 77, 29, 72, 71],⟨areaIndex (1,3,8),true,(112117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[44, 24, 23, 78, 83, 68, 67],⟨areaIndex (2,3,8),true,(224051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[45, 25, 24, 79, 21, 3, 9],⟨areaIndex (3,7,8),true,(5613/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[44, 29, 73, 77, 87, 83, 21],⟨areaIndex (0,7,8),true,(61607/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(61607/500000)⟩, ⟨areaIndex (3,7,8),true,(5613/40000)⟩, ⟨areaIndex (2,3,8),true,(224051/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(112117/500000)⟩, ⟨areaIndex (1,7,8),true,(48807/500000)⟩, ⟨areaIndex (3,4,7),true,(28321/250000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(11693/40000)⟩,
   ⟨areaIndex (1,2,5),true,(38943/125000)⟩, ⟨areaIndex (4,5,7),true,(164003/500000)⟩, ⟨areaIndex (3,5,7),true,(66763/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[45, 30, 74, 78, 18, 20, 59],⟨areaIndex (4,7,8),true,(25989/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[45, 30, 22, 79, 74, 69, 59],⟨areaIndex (3,7,9),true,(60467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[45, 59, 30, 5, 11, 9],⟨areaIndex (2,5,8),false,(36697/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 60, 15, 5, 95, 36, 93],⟨areaIndex (0,1,8),true,(26867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[11, 61, 16, 6, 12, 19],⟨areaIndex (0,5,8),true,(73931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[12, 62, 17, 7, 14, 80],⟨areaIndex (1,5,8),true,(128389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 63, 18, 8, 77, 44],⟨areaIndex (2,4,8),false,(432743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[45, 17, 72, 36, 92, 15],⟨areaIndex (0,2,7),true,(102647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 32, 71, 73, 17, 85],⟨areaIndex (1,2,7),true,(93537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 33, 72, 74, 76, 29],⟨areaIndex (2,4,7),true,(136363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[46, 26, 72, 75, 102, 100, 97],⟨areaIndex (0,1,7),true,(7169/62500)⟩⟩, .regular ⟨.polynomial 28,[74, 12],⟨areaIndex (2,3,5),true,(29607/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(29607/40000)⟩, ⟨areaIndex (0,1,7),true,(7169/62500)⟩, ⟨areaIndex (2,4,7),true,(136363/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93537/1000000)⟩, ⟨areaIndex (0,2,7),true,(102647/1000000)⟩, ⟨areaIndex (2,4,8),false,(432743/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(128389/500000)⟩, ⟨areaIndex (0,5,8),true,(73931/500000)⟩, ⟨areaIndex (0,1,8),true,(26867/200000)⟩,
   ⟨areaIndex (2,5,8),false,(36697/62500)⟩, ⟨areaIndex (3,7,9),true,(60467/500000)⟩, ⟨areaIndex (4,7,8),true,(25989/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[75, 11],⟨areaIndex (2,4,5),true,(351903/500000)⟩⟩, .regular ⟨.polynomial 30,[2, 93, 85],⟨areaIndex (0,1,9),true,(9397/31250)⟩⟩,
   .regular ⟨.polynomial 31,[6, 14, 77],⟨areaIndex (0,2,8),true,(318861/1000000)⟩⟩, .regular ⟨.polynomial 32,[37, 10, 72],⟨areaIndex (0,3,5),true,(37333/100000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 20, 79],⟨areaIndex (1,2,8),true,(284151/1000000)⟩⟩, .regular ⟨.polynomial 34,[91, 89, 15],⟨areaIndex (1,3,9),true,(153467/500000)⟩⟩,
   .regular ⟨.polynomial 35,[75, 19, 42],⟨areaIndex (3,5,7),true,(372431/1000000)⟩⟩, .regular ⟨.polynomial 2,[109, 1, 5, 94, 59],⟨areaIndex (0,1,3),true,(1801/8000)⟩⟩,
   .regular ⟨.polynomial 36,[105, 85, 28, 10, 58],⟨areaIndex (0,2,7),true,(4369/40000)⟩⟩, .regular ⟨.polynomial 37,[30, 84, 4, 86, 18],⟨areaIndex (1,2,7),true,(94353/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 85, 24, 87, 19],⟨areaIndex (2,3,7),true,(6109/40000)⟩⟩, .regular ⟨.polynomial 5,[10, 86, 43, 88, 20],⟨areaIndex (2,4,7),true,(34479/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(34479/250000)⟩, ⟨areaIndex (2,3,7),true,(6109/40000)⟩, ⟨areaIndex (1,2,7),true,(94353/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(4369/40000)⟩, ⟨areaIndex (0,1,3),true,(1801/8000)⟩, ⟨areaIndex (3,5,7),true,(372431/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(153467/500000)⟩, ⟨areaIndex (1,2,8),true,(284151/1000000)⟩, ⟨areaIndex (0,3,5),true,(37333/100000)⟩,
   ⟨areaIndex (0,2,8),true,(318861/1000000)⟩, ⟨areaIndex (0,1,9),true,(9397/31250)⟩, ⟨areaIndex (2,4,5),true,(351903/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[110, 82, 107, 92, 30],⟨areaIndex (0,3,9),true,(8489/50000)⟩⟩, .regular ⟨.polynomial 39,[13, 83, 93, 86, 31],⟨areaIndex (3,5,9),true,(253219/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[111, 85, 107, 97, 19],⟨areaIndex (0,3,4),true,(155847/1000000)⟩⟩, .regular ⟨.polynomial 41,[35, 84, 11, 39, 34],⟨areaIndex (0,5,8),true,(16379/100000)⟩⟩,
   .regular ⟨.polynomial 42,[37, 9, 103, 93, 35],⟨areaIndex (1,5,7),true,(192241/1000000)⟩⟩, .regular ⟨.polynomial 7,[16, 86, 41, 90, 36],⟨areaIndex (4,5,8),true,(211/2000)⟩⟩,
   .regular ⟨.polynomial 10,[95, 33, 93, 105, 42, 104, 75],⟨areaIndex (5,7,8),true,(15767/100000)⟩⟩, .regular ⟨.polynomial 12,[4, 43, 90, 39, 112, 19, 69],⟨areaIndex (0,3,8),true,(83197/500000)⟩⟩,
   .regular ⟨.polynomial 43,[30, 40, 112, 20, 7, 97, 68],⟨areaIndex (0,3,7),true,(9409/62500)⟩⟩, .regular ⟨.polynomial 13,[109, 98, 38, 42, 107, 20, 40],⟨areaIndex (1,4,7),true,(31947/250000)⟩⟩,
   .regular ⟨.polynomial 44,[108, 46, 35, 43, 37, 99, 41],⟨areaIndex (1,7,8),true,(104527/1000000)⟩⟩, .regular ⟨.polynomial 14,[120, 92, 116, 23, 20, 96, 83],⟨areaIndex (2,4,8),true,(11001/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(11001/62500)⟩, ⟨areaIndex (1,7,8),true,(104527/1000000)⟩, ⟨areaIndex (1,4,7),true,(31947/250000)⟩,
   ⟨areaIndex (0,3,7),true,(9409/62500)⟩, ⟨areaIndex (0,3,8),true,(83197/500000)⟩, ⟨areaIndex (5,7,8),true,(15767/100000)⟩,
   ⟨areaIndex (4,5,8),true,(211/2000)⟩, ⟨areaIndex (1,5,7),true,(192241/1000000)⟩, ⟨areaIndex (0,5,8),true,(16379/100000)⟩,
   ⟨areaIndex (0,3,4),true,(155847/1000000)⟩, ⟨areaIndex (3,5,9),true,(253219/1000000)⟩, ⟨areaIndex (0,3,9),true,(8489/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[16, 6, 111, 117, 126, 95, 84],⟨areaIndex (1,4,8),true,(103091/1000000)⟩⟩, .regular ⟨.polynomial 45,[25, 117, 21, 99, 45, 35, 87],⟨areaIndex (5,7,9),true,(16223/100000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 38, 101],⟨areaIndex (0,2,8),true,(325439/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 11, 96],⟨areaIndex (0,3,5),true,(26449/62500)⟩⟩,
   .regular ⟨.polynomial 19,[121, 12, 10],⟨areaIndex (0,4,5),true,(36229/100000)⟩⟩, .regular ⟨.polynomial 20,[19, 115, 18],⟨areaIndex (1,2,3),true,(170039/500000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 7, 105],⟨areaIndex (1,2,8),true,(7297/25000)⟩⟩, .regular ⟨.polynomial 21,[108, 106, 12],⟨areaIndex (2,5,8),true,(34367/100000)⟩⟩,
   .regular ⟨.polynomial 22,[101, 45, 13],⟨areaIndex (3,5,7),true,(78199/200000)⟩⟩, .regular ⟨.polynomial 23,[15, 44, 14],⟨areaIndex (4,5,7),true,(183563/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(170039/500000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (0,2,5),true,(36229/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(36229/100000)⟩, ⟨areaIndex (1,2,5),true,(170039/500000)⟩, ⟨areaIndex (4,5,7),true,(183563/500000)⟩,
   ⟨areaIndex (3,5,7),true,(78199/200000)⟩, ⟨areaIndex (2,5,8),true,(34367/100000)⟩, ⟨areaIndex (1,2,8),true,(7297/25000)⟩,
   ⟨areaIndex (1,2,3),true,(170039/500000)⟩, ⟨areaIndex (0,4,5),true,(36229/100000)⟩, ⟨areaIndex (0,3,5),true,(26449/62500)⟩,
   ⟨areaIndex (0,2,8),true,(325439/1000000)⟩, ⟨areaIndex (5,7,9),true,(16223/100000)⟩, ⟨areaIndex (1,4,8),true,(103091/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[35],⟨areaIndex (2,3,4),false,(148097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[100, 121, 129, 38, 22, 125, 107],⟨areaIndex (3,4,7),true,(57657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[100, 27, 17, 29, 131, 14, 109],⟨areaIndex (4,7,8),true,(21519/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[98, 21, 23, 132, 31, 127, 126],⟨areaIndex (1,3,8),true,(5677/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[99, 22, 24, 133, 41, 18, 23],⟨areaIndex (1,7,8),true,(126759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[100, 23, 25, 134, 139, 124, 41],⟨areaIndex (2,3,8),true,(233253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[101, 24, 26, 135, 21, 4, 9],⟨areaIndex (3,7,8),true,(153147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[100, 32, 129, 33, 51, 16, 23],⟨areaIndex (0,7,8),true,(82151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[100, 32, 22, 34, 38, 124, 114],⟨areaIndex (3,7,9),true,(131027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[98, 27, 51, 20, 39, 115, 31],⟨areaIndex (3,8,9),true,(137337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[65, 115, 14, 4, 150, 38, 148],⟨areaIndex (0,1,8),true,(143063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[66, 116, 15, 5, 11, 19],⟨areaIndex (0,5,8),true,(39499/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(39499/200000)⟩, ⟨areaIndex (0,1,8),true,(143063/1000000)⟩, ⟨areaIndex (3,8,9),true,(137337/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(131027/1000000)⟩, ⟨areaIndex (0,7,8),true,(82151/500000)⟩, ⟨areaIndex (3,7,8),true,(153147/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(233253/1000000)⟩, ⟨areaIndex (1,7,8),true,(126759/1000000)⟩, ⟨areaIndex (1,3,8),true,(5677/25000)⟩,
   ⟨areaIndex (4,7,8),true,(21519/200000)⟩, ⟨areaIndex (3,4,7),true,(57657/500000)⟩, ⟨areaIndex (2,3,4),false,(148097/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[67, 117, 16, 6, 13, 135],⟨areaIndex (1,5,8),true,(136271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[68, 118, 17, 7, 132, 99],⟨areaIndex (2,4,8),false,(103069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[69, 119, 18, 8, 69],⟨areaIndex (2,5,8),false,(580747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[101, 17, 128, 39, 148, 15],⟨areaIndex (0,2,7),true,(60343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 33, 127, 129, 17, 21],⟨areaIndex (1,2,7),true,(253/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 34, 128, 130, 52, 29],⟨areaIndex (2,4,7),true,(140893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[102, 28, 128, 131, 158, 156, 52],⟨areaIndex (0,1,7),true,(117237/1000000)⟩⟩, .regular ⟨.polynomial 28,[130, 12],⟨areaIndex (2,3,5),true,(752997/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[131, 17],⟨areaIndex (2,4,5),true,(141489/200000)⟩⟩, .regular ⟨.polynomial 30,[2, 149, 141],⟨areaIndex (0,1,9),true,(303237/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 14, 133],⟨areaIndex (0,2,8),true,(94497/250000)⟩⟩, .regular ⟨.polynomial 32,[39, 11, 128],⟨areaIndex (0,3,5),true,(456889/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(456889/1000000)⟩, ⟨areaIndex (0,2,8),true,(94497/250000)⟩, ⟨areaIndex (0,1,9),true,(303237/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(141489/200000)⟩, ⟨areaIndex (2,3,5),true,(752997/1000000)⟩, ⟨areaIndex (0,1,7),true,(117237/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(140893/1000000)⟩, ⟨areaIndex (1,2,7),true,(253/2500)⟩, ⟨areaIndex (0,2,7),true,(60343/500000)⟩,
   ⟨areaIndex (2,5,8),false,(580747/1000000)⟩, ⟨areaIndex (2,4,8),false,(103069/250000)⟩, ⟨areaIndex (1,5,8),true,(136271/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[7, 19, 135],⟨areaIndex (1,2,8),true,(320959/1000000)⟩⟩, .regular ⟨.polynomial 34,[147, 145, 16],⟨areaIndex (1,3,9),true,(317027/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[131, 19, 43],⟨areaIndex (3,5,7),true,(403817/1000000)⟩⟩, .regular ⟨.polynomial 2,[165, 1, 5, 150, 115],⟨areaIndex (0,1,3),true,(45549/200000)⟩⟩,
   .regular ⟨.polynomial 36,[161, 141, 28, 10, 114],⟨areaIndex (0,2,7),true,(121909/1000000)⟩⟩, .regular ⟨.polynomial 37,[30, 140, 4, 142, 14],⟨areaIndex (1,2,7),true,(105857/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 141, 24, 143, 15],⟨areaIndex (2,3,7),true,(9871/62500)⟩⟩, .regular ⟨.polynomial 5,[10, 142, 43, 144, 16],⟨areaIndex (2,4,7),true,(35369/250000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 54, 8, 6, 123],⟨areaIndex (0,3,9),true,(8181/40000)⟩⟩, .regular ⟨.polynomial 39,[13, 139, 149, 142, 32],⟨areaIndex (3,5,9),true,(265629/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[167, 141, 163, 153, 20],⟨areaIndex (0,3,4),true,(2556/15625)⟩⟩, .regular ⟨.polynomial 41,[35, 140, 11, 39, 90],⟨areaIndex (0,5,8),true,(105133/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(105133/500000)⟩, ⟨areaIndex (0,3,4),true,(2556/15625)⟩, ⟨areaIndex (3,5,9),true,(265629/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(8181/40000)⟩, ⟨areaIndex (2,4,7),true,(35369/250000)⟩, ⟨areaIndex (2,3,7),true,(9871/62500)⟩,
   ⟨areaIndex (1,2,7),true,(105857/1000000)⟩, ⟨areaIndex (0,2,7),true,(121909/1000000)⟩, ⟨areaIndex (0,1,3),true,(45549/200000)⟩,
   ⟨areaIndex (3,5,7),true,(403817/1000000)⟩, ⟨areaIndex (1,3,9),true,(317027/1000000)⟩, ⟨areaIndex (1,2,8),true,(320959/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[37, 9, 159, 149, 91],⟨areaIndex (1,5,7),true,(107863/500000)⟩⟩, .regular ⟨.polynomial 7,[16, 142, 41, 146, 92],⟨areaIndex (4,5,8),true,(1684/15625)⟩⟩,
   .regular ⟨.polynomial 10,[151, 34, 149, 161, 42, 160, 131],⟨areaIndex (5,7,8),true,(160539/1000000)⟩⟩, .regular ⟨.polynomial 49,[159, 39, 167, 40, 17, 152, 123],⟨areaIndex (0,1,7),true,(117347/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 44, 147, 40, 169, 20, 126],⟨areaIndex (0,3,8),true,(7257/40000)⟩⟩, .regular ⟨.polynomial 43,[32, 41, 169, 21, 8, 154, 125],⟨areaIndex (0,3,7),true,(1713/10000)⟩⟩,
   .regular ⟨.polynomial 13,[166, 155, 40, 43, 164, 21, 97],⟨areaIndex (1,4,7),true,(66243/500000)⟩⟩, .regular ⟨.polynomial 14,[176, 148, 172, 23, 20, 152, 139],⟨areaIndex (2,4,8),true,(183619/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 6, 167, 173, 182, 151, 140],⟨areaIndex (1,4,8),true,(51997/500000)⟩⟩, .regular ⟨.polynomial 45,[25, 173, 21, 155, 45, 36, 143],⟨areaIndex (5,7,9),true,(186851/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 174, 166],⟨areaIndex (0,1,9),true,(303347/1000000)⟩⟩, .regular ⟨.polynomial 51,[18, 5, 16],⟨areaIndex (0,2,3),true,(90229/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(90229/200000)⟩, ⟨areaIndex (0,1,9),true,(303347/1000000)⟩, ⟨areaIndex (5,7,9),true,(186851/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(51997/500000)⟩, ⟨areaIndex (2,4,8),true,(183619/1000000)⟩, ⟨areaIndex (1,4,7),true,(66243/500000)⟩,
   ⟨areaIndex (0,3,7),true,(1713/10000)⟩, ⟨areaIndex (0,3,8),true,(7257/40000)⟩, ⟨areaIndex (0,1,7),true,(117347/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(160539/1000000)⟩, ⟨areaIndex (4,5,8),true,(1684/15625)⟩, ⟨areaIndex (1,5,7),true,(107863/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[19, 40, 159],⟨areaIndex (0,2,8),true,(379211/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 13, 154],⟨areaIndex (0,3,5),true,(484691/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[179, 14, 12],⟨areaIndex (0,4,5),true,(205521/500000)⟩⟩, .regular ⟨.polynomial 20,[21, 173, 20],⟨areaIndex (1,2,3),true,(356793/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 47, 163],⟨areaIndex (1,2,8),true,(20351/62500)⟩⟩, .regular ⟨.polynomial 21,[166, 164, 14],⟨areaIndex (2,5,8),true,(346539/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[159, 47, 15],⟨areaIndex (3,5,7),true,(203343/500000)⟩⟩, .regular ⟨.polynomial 23,[17, 52, 16],⟨areaIndex (4,5,7),true,(37591/100000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(356793/1000000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (0,2,5),true,(205521/500000)⟩⟩,
   .regular ⟨.polynomial 27,[37],⟨areaIndex (2,3,4),false,(58511/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[158, 179, 187, 19, 24, 183, 165],⟨areaIndex (3,4,7),true,(58307/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(58307/500000)⟩, ⟨areaIndex (2,3,4),false,(58511/200000)⟩, ⟨areaIndex (0,2,5),true,(205521/500000)⟩,
   ⟨areaIndex (1,2,5),true,(356793/1000000)⟩, ⟨areaIndex (4,5,7),true,(37591/100000)⟩, ⟨areaIndex (3,5,7),true,(203343/500000)⟩,
   ⟨areaIndex (2,5,8),true,(346539/1000000)⟩, ⟨areaIndex (1,2,8),true,(20351/62500)⟩, ⟨areaIndex (1,2,3),true,(356793/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(205521/500000)⟩, ⟨areaIndex (0,3,5),true,(484691/1000000)⟩, ⟨areaIndex (0,2,8),true,(379211/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[159, 180, 188, 20, 19, 56, 50],⟨areaIndex (3,7,8),true,(159819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[159, 30, 19, 32, 190, 17, 168],⟨areaIndex (4,7,8),true,(111129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[157, 24, 26, 191, 34, 186, 185],⟨areaIndex (1,3,8),true,(227627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[158, 25, 27, 192, 23, 20, 26],⟨areaIndex (1,7,8),true,(133241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[159, 26, 28, 193, 16, 183, 44],⟨areaIndex (2,3,8),true,(120349/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[158, 34, 187, 35, 54, 16, 24],⟨areaIndex (0,7,8),true,(180559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[158, 34, 23, 36, 40, 182, 172],⟨areaIndex (3,7,9),true,(133849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[156, 29, 54, 22, 41, 173, 33],⟨areaIndex (3,8,9),true,(8797/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[123, 13, 181, 37, 11, 191],⟨areaIndex (1,5,7),true,(224297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[124, 174, 15, 4, 209, 41, 207],⟨areaIndex (0,1,8),true,(72241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[125, 175, 16, 5, 12, 20],⟨areaIndex (0,5,8),true,(227333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[126, 176, 17, 6, 14, 194],⟨areaIndex (1,5,8),true,(3453/12500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(3453/12500)⟩, ⟨areaIndex (0,5,8),true,(227333/1000000)⟩, ⟨areaIndex (0,1,8),true,(72241/500000)⟩,
   ⟨areaIndex (1,5,7),true,(224297/1000000)⟩, ⟨areaIndex (3,8,9),true,(8797/62500)⟩, ⟨areaIndex (3,7,9),true,(133849/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(180559/1000000)⟩, ⟨areaIndex (2,3,8),true,(120349/500000)⟩, ⟨areaIndex (1,7,8),true,(133241/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(227627/1000000)⟩, ⟨areaIndex (4,7,8),true,(111129/1000000)⟩, ⟨areaIndex (3,7,8),true,(159819/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[127, 177, 18, 7, 191, 158],⟨areaIndex (2,4,8),false,(409113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[128, 178, 19, 8, 128],⟨areaIndex (2,5,8),false,(286651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[160, 18, 187, 42, 207, 16],⟨areaIndex (0,2,7),true,(32493/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 36, 186, 188, 18, 22],⟨areaIndex (1,2,7),true,(110699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[160, 30, 186, 189, 216, 214, 29],⟨areaIndex (0,1,7),true,(58773/500000)⟩⟩, .regular ⟨.polynomial 28,[188, 16],⟨areaIndex (2,3,5),true,(759669/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[189, 16],⟨areaIndex (2,4,5),true,(710979/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 207, 199],⟨areaIndex (0,1,9),true,(151773/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 14, 191],⟨areaIndex (0,2,8),true,(403531/1000000)⟩⟩, .regular ⟨.polynomial 32,[40, 10, 186],⟨areaIndex (0,3,5),true,(250879/500000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 18, 193],⟨areaIndex (1,2,8),true,(16847/50000)⟩⟩, .regular ⟨.polynomial 34,[205, 203, 16],⟨areaIndex (1,3,9),true,(319849/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(319849/1000000)⟩, ⟨areaIndex (1,2,8),true,(16847/50000)⟩, ⟨areaIndex (0,3,5),true,(250879/500000)⟩,
   ⟨areaIndex (0,2,8),true,(403531/1000000)⟩, ⟨areaIndex (0,1,9),true,(151773/500000)⟩, ⟨areaIndex (2,4,5),true,(710979/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(759669/1000000)⟩, ⟨areaIndex (0,1,7),true,(58773/500000)⟩, ⟨areaIndex (1,2,7),true,(110699/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(32493/250000)⟩, ⟨areaIndex (2,5,8),false,(286651/500000)⟩, ⟨areaIndex (2,4,8),false,(409113/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 52,[15, 204, 38],⟨areaIndex (1,5,9),true,(126037/250000)⟩⟩, .regular ⟨.polynomial 35,[190, 24, 46],⟨areaIndex (3,5,7),true,(206679/500000)⟩⟩,
   .regular ⟨.polynomial 2,[224, 2, 6, 209, 174],⟨areaIndex (0,1,3),true,(114109/500000)⟩⟩, .regular ⟨.polynomial 53,[29, 198, 6, 200, 13],⟨areaIndex (0,2,7),true,(66069/500000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 199, 5, 201, 14],⟨areaIndex (1,2,7),true,(14067/125000)⟩⟩, .regular ⟨.polynomial 4,[11, 200, 24, 202, 15],⟨areaIndex (2,3,7),true,(162277/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 201, 46, 203, 16],⟨areaIndex (2,4,7),true,(907/6250)⟩⟩, .regular ⟨.polynomial 48,[4, 57, 9, 7, 182],⟨areaIndex (0,3,9),true,(223303/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 198, 208, 201, 33],⟨areaIndex (3,5,9),true,(135527/500000)⟩⟩, .regular ⟨.polynomial 40,[226, 200, 222, 212, 20],⟨areaIndex (0,3,4),true,(164849/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[36, 199, 12, 40, 149],⟨areaIndex (0,5,8),true,(116927/500000)⟩⟩, .regular ⟨.polynomial 42,[38, 9, 218, 208, 150],⟨areaIndex (1,5,7),true,(226921/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(226921/1000000)⟩, ⟨areaIndex (0,5,8),true,(116927/500000)⟩, ⟨areaIndex (0,3,4),true,(164849/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(135527/500000)⟩, ⟨areaIndex (0,3,9),true,(223303/1000000)⟩, ⟨areaIndex (2,4,7),true,(907/6250)⟩,
   ⟨areaIndex (2,3,7),true,(162277/1000000)⟩, ⟨areaIndex (1,2,7),true,(14067/125000)⟩, ⟨areaIndex (0,2,7),true,(66069/500000)⟩,
   ⟨areaIndex (0,1,3),true,(114109/500000)⟩, ⟨areaIndex (3,5,7),true,(206679/500000)⟩, ⟨areaIndex (1,5,9),true,(126037/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 7,[17, 201, 42, 205, 151],⟨areaIndex (4,5,8),true,(108433/1000000)⟩⟩, .regular ⟨.polynomial 10,[210, 34, 208, 220, 43, 219, 190],⟨areaIndex (5,7,8),true,(160997/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[218, 40, 226, 41, 18, 211, 182],⟨areaIndex (0,1,7),true,(125023/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 45, 206, 41, 228, 21, 185],⟨areaIndex (0,3,8),true,(94151/500000)⟩⟩,
   .regular ⟨.polynomial 43,[33, 42, 228, 22, 8, 213, 184],⟨areaIndex (0,3,7),true,(9187/50000)⟩⟩, .regular ⟨.polynomial 13,[225, 214, 41, 44, 223, 22, 156],⟨areaIndex (1,4,7),true,(27097/200000)⟩⟩,
   .regular ⟨.polynomial 14,[235, 207, 231, 24, 21, 211, 198],⟨areaIndex (2,4,8),true,(187023/1000000)⟩⟩, .regular ⟨.polynomial 15,[16, 6, 226, 232, 241, 210, 199],⟨areaIndex (1,4,8),true,(52111/500000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 0, 19, 211, 20, 7, 195],⟨areaIndex (4,8,9),true,(110907/1000000)⟩⟩, .regular ⟨.polynomial 45,[27, 233, 23, 215, 47, 38, 203],⟨areaIndex (5,7,9),true,(12579/62500)⟩⟩,
   .regular ⟨.polynomial 50,[7, 234, 226],⟨areaIndex (0,1,9),true,(311023/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 6, 17],⟨areaIndex (0,2,3),true,(95631/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(95631/200000)⟩, ⟨areaIndex (0,1,9),true,(311023/1000000)⟩, ⟨areaIndex (5,7,9),true,(12579/62500)⟩,
   ⟨areaIndex (4,8,9),true,(110907/1000000)⟩, ⟨areaIndex (1,4,8),true,(52111/500000)⟩, ⟨areaIndex (2,4,8),true,(187023/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(27097/200000)⟩, ⟨areaIndex (0,3,7),true,(9187/50000)⟩, ⟨areaIndex (0,3,8),true,(94151/500000)⟩,
   ⟨areaIndex (0,1,7),true,(125023/1000000)⟩, ⟨areaIndex (5,7,8),true,(160997/1000000)⟩, ⟨areaIndex (4,5,8),true,(108433/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[20, 42, 219],⟨areaIndex (0,2,8),true,(405697/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 14, 214],⟨areaIndex (0,3,5),true,(128789/250000)⟩⟩,
   .regular ⟨.polynomial 19,[239, 15, 13],⟨areaIndex (0,4,5),true,(435287/1000000)⟩⟩, .regular ⟨.polynomial 20,[22, 233, 21],⟨areaIndex (1,2,3),true,(367813/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 48, 223],⟨areaIndex (1,2,8),true,(338777/1000000)⟩⟩, .regular ⟨.polynomial 21,[226, 224, 15],⟨areaIndex (2,5,8),true,(346997/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[227, 224, 8],⟨areaIndex (2,5,9),true,(6051/15625)⟩⟩, .regular ⟨.polynomial 22,[220, 54, 17],⟨areaIndex (3,5,7),true,(51727/125000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(367813/1000000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (0,2,5),true,(435287/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[39],⟨areaIndex (2,3,4),false,(289021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[218, 239, 247, 20, 25, 243, 225],⟨areaIndex (3,4,7),true,(58413/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(58413/500000)⟩, ⟨areaIndex (2,3,4),false,(289021/1000000)⟩, ⟨areaIndex (0,2,5),true,(435287/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(367813/1000000)⟩, ⟨areaIndex (3,5,7),true,(51727/125000)⟩, ⟨areaIndex (2,5,9),true,(6051/15625)⟩,
   ⟨areaIndex (2,5,8),true,(346997/1000000)⟩, ⟨areaIndex (1,2,8),true,(338777/1000000)⟩, ⟨areaIndex (1,2,3),true,(367813/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(435287/1000000)⟩, ⟨areaIndex (0,3,5),true,(128789/250000)⟩, ⟨areaIndex (0,2,8),true,(405697/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[219, 240, 248, 21, 20, 57, 52],⟨areaIndex (3,7,8),true,(81667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[219, 31, 20, 33, 250, 18, 228],⟨areaIndex (4,7,8),true,(14147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[217, 25, 27, 251, 35, 246, 245],⟨areaIndex (1,3,8),true,(227747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[218, 26, 28, 252, 24, 21, 27],⟨areaIndex (1,7,8),true,(140389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[219, 27, 29, 253, 16, 243, 46],⟨areaIndex (2,3,8),true,(122777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[218, 35, 247, 36, 55, 16, 25],⟨areaIndex (0,7,8),true,(186591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[218, 35, 24, 37, 42, 242, 232],⟨areaIndex (3,7,9),true,(135429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[216, 30, 55, 23, 43, 233, 34],⟨areaIndex (3,8,9),true,(2218/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[183, 12, 241, 38, 11, 251],⟨areaIndex (1,5,7),true,(232129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[184, 234, 15, 4, 269, 42, 267],⟨areaIndex (0,1,8),true,(144731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[185, 235, 16, 5, 12, 20],⟨areaIndex (0,5,8),true,(241719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[186, 236, 17, 6, 14, 254],⟨areaIndex (1,5,8),true,(138843/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(138843/500000)⟩, ⟨areaIndex (0,5,8),true,(241719/1000000)⟩, ⟨areaIndex (0,1,8),true,(144731/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(232129/1000000)⟩, ⟨areaIndex (3,8,9),true,(2218/15625)⟩, ⟨areaIndex (3,7,9),true,(135429/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(186591/1000000)⟩, ⟨areaIndex (2,3,8),true,(122777/500000)⟩, ⟨areaIndex (1,7,8),true,(140389/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(227747/1000000)⟩, ⟨areaIndex (4,7,8),true,(14147/125000)⟩, ⟨areaIndex (3,7,8),true,(81667/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[187, 237, 18, 7, 251, 218],⟨areaIndex (2,4,8),false,(12769/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[188, 238, 19, 8, 188],⟨areaIndex (2,5,8),false,(284223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 36, 245, 247, 16, 25],⟨areaIndex (0,2,7),true,(34397/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 37, 246, 248, 18, 22],⟨areaIndex (1,2,7),true,(289/2500)⟩⟩,
   .regular ⟨.polynomial 28,[247, 15],⟨areaIndex (2,3,5),true,(47699/62500)⟩⟩, .regular ⟨.polynomial 29,[248, 15],⟨areaIndex (2,4,5),true,(356513/500000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 12, 249],⟨areaIndex (0,2,8),true,(417179/1000000)⟩⟩, .regular ⟨.polynomial 32,[39, 8, 244],⟨areaIndex (0,3,5),true,(523021/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 16, 251],⟨areaIndex (1,2,8),true,(348989/1000000)⟩⟩, .regular ⟨.polynomial 34,[263, 261, 14],⟨areaIndex (1,3,9),true,(321429/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 262, 36],⟨areaIndex (1,5,9),true,(526393/1000000)⟩⟩, .regular ⟨.polynomial 35,[248, 22, 45],⟨areaIndex (3,5,7),true,(417331/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(417331/1000000)⟩, ⟨areaIndex (1,5,9),true,(526393/1000000)⟩, ⟨areaIndex (1,3,9),true,(321429/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(348989/1000000)⟩, ⟨areaIndex (0,3,5),true,(523021/1000000)⟩, ⟨areaIndex (0,2,8),true,(417179/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(356513/500000)⟩, ⟨areaIndex (2,3,5),true,(47699/62500)⟩, ⟨areaIndex (1,2,7),true,(289/2500)⟩,
   ⟨areaIndex (0,2,7),true,(34397/250000)⟩, ⟨areaIndex (2,5,8),false,(284223/500000)⟩, ⟨areaIndex (2,4,8),false,(12769/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 2,[282, 2, 37, 267, 232],⟨areaIndex (0,1,3),true,(14577/62500)⟩⟩, .regular ⟨.polynomial 53,[27, 256, 6, 258, 11],⟨areaIndex (0,2,7),true,(69733/500000)⟩⟩,
   .regular ⟨.polynomial 37,[29, 257, 5, 259, 12],⟨areaIndex (1,2,7),true,(117271/1000000)⟩⟩, .regular ⟨.polynomial 56,[266, 32, 263, 9, 202],⟨areaIndex (2,4,9),true,(61837/500000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 259, 23, 261, 14],⟨areaIndex (2,3,7),true,(165033/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 260, 46, 262, 15],⟨areaIndex (2,4,7),true,(147251/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 57, 10, 8, 241],⟨areaIndex (0,3,9),true,(233629/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 257, 267, 260, 32],⟨areaIndex (3,5,9),true,(275499/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[285, 259, 281, 271, 19],⟨areaIndex (0,3,4),true,(41263/250000)⟩⟩, .regular ⟨.polynomial 41,[35, 258, 13, 39, 208],⟨areaIndex (0,5,8),true,(30591/125000)⟩⟩,
   .regular ⟨.polynomial 42,[37, 10, 277, 267, 209],⟨areaIndex (1,5,7),true,(46711/200000)⟩⟩, .regular ⟨.polynomial 7,[17, 260, 41, 264, 210],⟨areaIndex (4,5,8),true,(10869/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(10869/100000)⟩, ⟨areaIndex (1,5,7),true,(46711/200000)⟩, ⟨areaIndex (0,5,8),true,(30591/125000)⟩,
   ⟨areaIndex (0,3,4),true,(41263/250000)⟩, ⟨areaIndex (3,5,9),true,(275499/1000000)⟩, ⟨areaIndex (0,3,9),true,(233629/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(147251/1000000)⟩, ⟨areaIndex (2,3,7),true,(165033/1000000)⟩, ⟨areaIndex (2,4,9),true,(61837/500000)⟩,
   ⟨areaIndex (1,2,7),true,(117271/1000000)⟩, ⟨areaIndex (0,2,7),true,(69733/500000)⟩, ⟨areaIndex (0,1,3),true,(14577/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 10,[269, 33, 267, 279, 42, 278, 249],⟨areaIndex (5,7,8),true,(80537/500000)⟩⟩, .regular ⟨.polynomial 49,[277, 39, 285, 40, 50, 270, 241],⟨areaIndex (0,1,7),true,(13001/100000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 44, 265, 40, 287, 21, 244],⟨areaIndex (0,3,8),true,(47849/250000)⟩⟩, .regular ⟨.polynomial 43,[32, 41, 287, 22, 8, 272, 243],⟨areaIndex (0,3,7),true,(19029/100000)⟩⟩,
   .regular ⟨.polynomial 13,[284, 273, 40, 43, 282, 22, 215],⟨areaIndex (1,4,7),true,(68599/500000)⟩⟩, .regular ⟨.polynomial 14,[294, 266, 290, 24, 22, 270, 257],⟨areaIndex (2,4,8),true,(47209/250000)⟩⟩,
   .regular ⟨.polynomial 57,[300, 57, 19, 291, 55, 6, 256],⟨areaIndex (1,4,8),true,(105749/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 0, 20, 270, 21, 7, 254],⟨areaIndex (4,8,9),true,(57073/500000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 292, 24, 274, 46, 37, 262],⟨areaIndex (5,7,9),true,(208549/1000000)⟩⟩, .regular ⟨.polynomial 50,[7, 293, 285],⟨areaIndex (0,1,9),true,(31601/100000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 6, 17],⟨areaIndex (0,2,3),true,(494789/1000000)⟩⟩, .regular ⟨.polynomial 46,[21, 41, 278],⟨areaIndex (0,2,8),true,(419057/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(419057/1000000)⟩, ⟨areaIndex (0,2,3),true,(494789/1000000)⟩, ⟨areaIndex (0,1,9),true,(31601/100000)⟩,
   ⟨areaIndex (5,7,9),true,(208549/1000000)⟩, ⟨areaIndex (4,8,9),true,(57073/500000)⟩, ⟨areaIndex (1,4,8),true,(105749/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(47209/250000)⟩, ⟨areaIndex (1,4,7),true,(68599/500000)⟩, ⟨areaIndex (0,3,7),true,(19029/100000)⟩,
   ⟨areaIndex (0,3,8),true,(47849/250000)⟩, ⟨areaIndex (0,1,7),true,(13001/100000)⟩, ⟨areaIndex (5,7,8),true,(80537/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 58,[22, 296, 278],⟨areaIndex (0,2,9),true,(162733/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 15, 274],⟨areaIndex (0,3,5),true,(132281/250000)⟩⟩,
   .regular ⟨.polynomial 19,[299, 16, 14],⟨areaIndex (0,4,5),true,(223209/500000)⟩⟩, .regular ⟨.polynomial 20,[24, 293, 22],⟨areaIndex (1,2,3),true,(46913/125000)⟩⟩,
   .regular ⟨.polynomial 47,[25, 48, 283],⟨areaIndex (1,2,8),true,(17533/50000)⟩⟩, .regular ⟨.polynomial 21,[286, 284, 16],⟨areaIndex (2,5,8),true,(173537/500000)⟩⟩,
   .regular ⟨.polynomial 55,[287, 284, 9],⟨areaIndex (2,5,9),true,(394549/1000000)⟩⟩, .regular ⟨.polynomial 22,[280, 54, 18],⟨areaIndex (3,5,7),true,(6522/15625)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(46913/125000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (0,2,5),true,(223209/500000)⟩⟩,
   .regular ⟨.polynomial 27,[40],⟨areaIndex (2,3,4),false,(143487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[278, 299, 307, 21, 26, 303, 285],⟨areaIndex (3,4,7),true,(5843/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5843/50000)⟩, ⟨areaIndex (2,3,4),false,(143487/500000)⟩, ⟨areaIndex (0,2,5),true,(223209/500000)⟩,
   ⟨areaIndex (1,2,5),true,(46913/125000)⟩, ⟨areaIndex (3,5,7),true,(6522/15625)⟩, ⟨areaIndex (2,5,9),true,(394549/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(173537/500000)⟩, ⟨areaIndex (1,2,8),true,(17533/50000)⟩, ⟨areaIndex (1,2,3),true,(46913/125000)⟩,
   ⟨areaIndex (0,4,5),true,(223209/500000)⟩, ⟨areaIndex (0,3,5),true,(132281/250000)⟩, ⟨areaIndex (0,2,9),true,(162733/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[279, 300, 308, 22, 21, 57, 52],⟨areaIndex (3,7,8),true,(16467/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[279, 32, 21, 35, 310, 19, 288],⟨areaIndex (4,7,8),true,(57149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[277, 26, 28, 311, 37, 306, 305],⟨areaIndex (1,3,8),true,(228471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[278, 27, 29, 312, 25, 22, 28],⟨areaIndex (1,7,8),true,(9043/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[279, 28, 30, 313, 17, 303, 47],⟨areaIndex (2,3,8),true,(9937/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[280, 29, 31, 314, 16, 37, 10],⟨areaIndex (2,8,9),true,(23051/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[279, 37, 308, 39, 56, 18, 27],⟨areaIndex (0,7,8),true,(189377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[279, 37, 26, 40, 45, 303, 293],⟨areaIndex (3,7,9),true,(4261/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[277, 32, 56, 25, 46, 294, 36],⟨areaIndex (3,8,9),true,(71527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[244, 13, 302, 40, 12, 312],⟨areaIndex (1,5,7),true,(237033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[245, 295, 16, 5, 330, 45, 328],⟨areaIndex (0,1,8),true,(146661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[246, 296, 17, 6, 13, 21],⟨areaIndex (0,5,8),true,(248249/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(248249/1000000)⟩, ⟨areaIndex (0,1,8),true,(146661/1000000)⟩, ⟨areaIndex (1,5,7),true,(237033/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(71527/500000)⟩, ⟨areaIndex (3,7,9),true,(4261/31250)⟩, ⟨areaIndex (0,7,8),true,(189377/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(23051/125000)⟩, ⟨areaIndex (2,3,8),true,(9937/40000)⟩, ⟨areaIndex (1,7,8),true,(9043/62500)⟩,
   ⟨areaIndex (1,3,8),true,(228471/1000000)⟩, ⟨areaIndex (4,7,8),true,(57149/500000)⟩, ⟨areaIndex (3,7,8),true,(16467/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[247, 297, 18, 7, 15, 315],⟨areaIndex (1,5,8),true,(69627/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[248, 298, 19, 8, 312, 279],⟨areaIndex (2,4,8),false,(408523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[249, 299, 20, 9, 249],⟨areaIndex (2,5,8),false,(22623/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 38, 306, 308, 17, 27],⟨areaIndex (0,2,7),true,(142313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 39, 307, 309, 19, 23],⟨areaIndex (1,2,7),true,(119373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[2, 40, 308, 310, 22, 11],⟨areaIndex (2,7,9),true,(119/1250)⟩⟩,
   .regular ⟨.polynomial 28,[309, 17],⟨areaIndex (2,3,5),true,(19113/25000)⟩⟩, .regular ⟨.polynomial 29,[310, 17],⟨areaIndex (2,4,5),true,(178537/250000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 13, 311],⟨areaIndex (0,2,8),true,(42469/100000)⟩⟩, .regular ⟨.polynomial 32,[42, 9, 306],⟨areaIndex (0,3,5),true,(106529/200000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 18, 313],⟨areaIndex (1,2,8),true,(357061/1000000)⟩⟩, .regular ⟨.polynomial 34,[325, 323, 15],⟨areaIndex (1,3,9),true,(20147/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(20147/62500)⟩, ⟨areaIndex (1,2,8),true,(357061/1000000)⟩, ⟨areaIndex (0,3,5),true,(106529/200000)⟩,
   ⟨areaIndex (0,2,8),true,(42469/100000)⟩, ⟨areaIndex (2,4,5),true,(178537/250000)⟩, ⟨areaIndex (2,3,5),true,(19113/25000)⟩,
   ⟨areaIndex (2,7,9),true,(119/1250)⟩, ⟨areaIndex (1,2,7),true,(119373/1000000)⟩, ⟨areaIndex (0,2,7),true,(142313/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(22623/40000)⟩, ⟨areaIndex (2,4,8),false,(408523/1000000)⟩, ⟨areaIndex (1,5,8),true,(69627/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 52,[14, 324, 39],⟨areaIndex (1,5,9),true,(269291/500000)⟩⟩, .regular ⟨.polynomial 59,[318, 7, 40],⟨areaIndex (2,5,9),true,(396749/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[344, 2, 40, 329, 294],⟨areaIndex (0,1,3),true,(59141/250000)⟩⟩, .regular ⟨.polynomial 53,[29, 318, 6, 320, 12],⟨areaIndex (0,2,7),true,(3581/25000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 319, 5, 321, 13],⟨areaIndex (1,2,7),true,(60213/500000)⟩⟩, .regular ⟨.polynomial 56,[328, 3, 325, 9, 264],⟨areaIndex (2,4,9),true,(125027/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 321, 25, 323, 15],⟨areaIndex (2,3,7),true,(166563/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 322, 49, 324, 16],⟨areaIndex (2,4,7),true,(148481/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[325, 26, 6, 323, 17],⟨areaIndex (2,7,9),true,(47781/500000)⟩⟩, .regular ⟨.polynomial 48,[6, 61, 11, 9, 304],⟨areaIndex (0,3,9),true,(239223/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 320, 330, 323, 35],⟨areaIndex (3,5,9),true,(277897/1000000)⟩⟩, .regular ⟨.polynomial 40,[348, 322, 344, 334, 21],⟨areaIndex (0,3,4),true,(165087/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(165087/1000000)⟩, ⟨areaIndex (3,5,9),true,(277897/1000000)⟩, ⟨areaIndex (0,3,9),true,(239223/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(47781/500000)⟩, ⟨areaIndex (2,4,7),true,(148481/1000000)⟩, ⟨areaIndex (2,3,7),true,(166563/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(125027/1000000)⟩, ⟨areaIndex (1,2,7),true,(60213/500000)⟩, ⟨areaIndex (0,2,7),true,(3581/25000)⟩,
   ⟨areaIndex (0,1,3),true,(59141/250000)⟩, ⟨areaIndex (2,5,9),true,(396749/1000000)⟩, ⟨areaIndex (1,5,9),true,(269291/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[38, 321, 14, 42, 271],⟨areaIndex (0,5,8),true,(62399/250000)⟩⟩, .regular ⟨.polynomial 7,[17, 322, 43, 326, 272],⟨areaIndex (4,5,8),true,(108813/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[331, 35, 329, 341, 44, 340, 311],⟨areaIndex (5,7,8),true,(80591/500000)⟩⟩, .regular ⟨.polynomial 61,[20, 61, 17, 10, 41, 341, 317],⟨areaIndex (1,5,7),true,(47897/200000)⟩⟩,
   .regular ⟨.polynomial 49,[340, 42, 348, 43, 54, 333, 304],⟨areaIndex (0,1,7),true,(26553/200000)⟩⟩, .regular ⟨.polynomial 12,[5, 47, 328, 43, 350, 22, 307],⟨areaIndex (0,3,8),true,(192739/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 44, 350, 23, 8, 335, 306],⟨areaIndex (0,3,7),true,(193507/1000000)⟩⟩, .regular ⟨.polynomial 13,[347, 336, 43, 46, 345, 23, 278],⟨areaIndex (1,4,7),true,(34573/250000)⟩⟩,
   .regular ⟨.polynomial 14,[357, 329, 353, 25, 23, 333, 320],⟨areaIndex (2,4,8),true,(189771/1000000)⟩⟩, .regular ⟨.polynomial 57,[363, 61, 20, 354, 59, 7, 319],⟨areaIndex (1,4,8),true,(108039/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 0, 21, 333, 22, 8, 317],⟨areaIndex (4,8,9),true,(116331/1000000)⟩⟩, .regular ⟨.polynomial 45,[28, 355, 25, 14, 49, 39, 325],⟨areaIndex (5,7,9),true,(8543/40000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(8543/40000)⟩, ⟨areaIndex (4,8,9),true,(116331/1000000)⟩, ⟨areaIndex (1,4,8),true,(108039/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(189771/1000000)⟩, ⟨areaIndex (1,4,7),true,(34573/250000)⟩, ⟨areaIndex (0,3,7),true,(193507/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(192739/1000000)⟩, ⟨areaIndex (0,1,7),true,(26553/200000)⟩, ⟨areaIndex (1,5,7),true,(47897/200000)⟩,
   ⟨areaIndex (5,7,8),true,(80591/500000)⟩, ⟨areaIndex (4,5,8),true,(108813/1000000)⟩, ⟨areaIndex (0,5,8),true,(62399/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 50,[7, 356, 348],⟨areaIndex (0,1,9),true,(63753/200000)⟩⟩, .regular ⟨.polynomial 51,[21, 6, 18],⟨areaIndex (0,2,3),true,(50331/100000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 43, 341],⟨areaIndex (0,2,8),true,(425617/1000000)⟩⟩, .regular ⟨.polynomial 58,[23, 359, 18],⟨areaIndex (0,2,9),true,(165901/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 15, 337],⟨areaIndex (0,3,5),true,(107067/200000)⟩⟩, .regular ⟨.polynomial 19,[362, 16, 15],⟨areaIndex (0,4,5),true,(451409/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[25, 356, 23],⟨areaIndex (1,2,3),true,(379989/1000000)⟩⟩, .regular ⟨.polynomial 47,[26, 51, 346],⟨areaIndex (1,2,8),true,(179057/500000)⟩⟩,
   .regular ⟨.polynomial 21,[349, 347, 17],⟨areaIndex (2,5,8),true,(173591/500000)⟩⟩, .regular ⟨.polynomial 55,[350, 24, 9],⟨areaIndex (2,5,9),true,(402137/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[343, 57, 19],⟨areaIndex (3,5,7),true,(104713/250000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(379989/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(379989/1000000)⟩, ⟨areaIndex (3,5,7),true,(104713/250000)⟩, ⟨areaIndex (2,5,9),true,(402137/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(173591/500000)⟩, ⟨areaIndex (1,2,8),true,(179057/500000)⟩, ⟨areaIndex (1,2,3),true,(379989/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(451409/1000000)⟩, ⟨areaIndex (0,3,5),true,(107067/200000)⟩, ⟨areaIndex (0,2,9),true,(165901/500000)⟩,
   ⟨areaIndex (0,2,8),true,(425617/1000000)⟩, ⟨areaIndex (0,2,3),true,(50331/100000)⟩, ⟨areaIndex (0,1,9),true,(63753/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 25,[6],⟨areaIndex (0,2,5),true,(451409/1000000)⟩⟩, .regular ⟨.polynomial 27,[41],⟨areaIndex (2,3,4),false,(71463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[341, 362, 370, 21, 26, 366, 348],⟨areaIndex (3,4,7),true,(58433/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[342, 363, 371, 22, 21, 60, 54],⟨areaIndex (3,7,8),true,(165749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[342, 33, 21, 36, 373, 19, 351],⟨areaIndex (4,7,8),true,(114869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[340, 27, 28, 374, 38, 369, 368],⟨areaIndex (1,3,8),true,(4579/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[341, 28, 29, 375, 25, 22, 26],⟨areaIndex (1,7,8),true,(73667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[342, 29, 30, 376, 17, 366, 48],⟨areaIndex (2,3,8),true,(3123/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[343, 30, 31, 377, 16, 38, 10],⟨areaIndex (2,8,9),true,(187239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[342, 38, 371, 40, 58, 18, 27],⟨areaIndex (0,7,8),true,(96019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[342, 38, 26, 41, 46, 366, 356],⟨areaIndex (3,7,9),true,(136891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[340, 33, 58, 25, 47, 357, 36],⟨areaIndex (3,8,9),true,(4499/31250)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(4499/31250)⟩, ⟨areaIndex (3,7,9),true,(136891/1000000)⟩, ⟨areaIndex (0,7,8),true,(96019/500000)⟩,
   ⟨areaIndex (2,8,9),true,(187239/1000000)⟩, ⟨areaIndex (2,3,8),true,(3123/12500)⟩, ⟨areaIndex (1,7,8),true,(73667/500000)⟩,
   ⟨areaIndex (1,3,8),true,(4579/20000)⟩, ⟨areaIndex (4,7,8),true,(114869/1000000)⟩, ⟨areaIndex (3,7,8),true,(165749/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(58433/500000)⟩, ⟨areaIndex (2,3,4),false,(71463/250000)⟩, ⟨areaIndex (0,2,5),true,(451409/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[307, 13, 365, 41, 12, 375],⟨areaIndex (1,5,7),true,(119897/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[308, 358, 16, 5, 393, 46, 391],⟨areaIndex (0,1,8),true,(147953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[309, 359, 17, 6, 13, 21],⟨areaIndex (0,5,8),true,(251201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[310, 360, 18, 7, 15, 378],⟨areaIndex (1,5,8),true,(279063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[311, 361, 19, 8, 375, 342],⟨areaIndex (2,4,8),false,(102101/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[312, 362, 20, 9, 312],⟨areaIndex (2,5,8),false,(1763/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 39, 369, 371, 17, 27],⟨areaIndex (0,2,7),true,(72287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 40, 370, 372, 19, 23],⟨areaIndex (1,2,7),true,(121673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 41, 371, 373, 61, 12],⟨areaIndex (2,3,7),true,(83607/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[3, 42, 372, 374, 23, 12],⟨areaIndex (2,7,9),true,(24289/250000)⟩⟩,
   .regular ⟨.polynomial 28,[373, 18],⟨areaIndex (2,3,5),true,(765599/1000000)⟩⟩, .regular ⟨.polynomial 29,[374, 18],⟨areaIndex (2,4,5),true,(714719/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(714719/1000000)⟩, ⟨areaIndex (2,3,5),true,(765599/1000000)⟩, ⟨areaIndex (2,7,9),true,(24289/250000)⟩,
   ⟨areaIndex (2,3,7),true,(83607/500000)⟩, ⟨areaIndex (1,2,7),true,(121673/1000000)⟩, ⟨areaIndex (0,2,7),true,(72287/500000)⟩,
   ⟨areaIndex (2,5,8),false,(1763/3125)⟩, ⟨areaIndex (2,4,8),false,(102101/250000)⟩, ⟨areaIndex (1,5,8),true,(279063/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(251201/1000000)⟩, ⟨areaIndex (0,1,8),true,(147953/1000000)⟩, ⟨areaIndex (1,5,7),true,(119897/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 62,[5, 41, 3],⟨areaIndex (0,2,3),true,(101059/200000)⟩⟩, .regular ⟨.polynomial 31,[6, 15, 376],⟨areaIndex (0,2,8),true,(107403/250000)⟩⟩,
   .regular ⟨.polynomial 32,[44, 11, 371],⟨areaIndex (0,3,5),true,(26847/50000)⟩⟩, .regular ⟨.polynomial 33,[7, 20, 378],⟨areaIndex (1,2,8),true,(362007/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[390, 388, 17],⟨areaIndex (1,3,9),true,(322891/1000000)⟩⟩, .regular ⟨.polynomial 52,[16, 389, 41],⟨areaIndex (1,5,9),true,(546369/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[383, 8, 42],⟨areaIndex (2,5,9),true,(403731/1000000)⟩⟩, .regular ⟨.polynomial 2,[409, 2, 42, 394, 359],⟨areaIndex (0,1,3),true,(238407/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[31, 383, 6, 385, 14],⟨areaIndex (0,2,7),true,(145233/1000000)⟩⟩, .regular ⟨.polynomial 37,[33, 384, 5, 386, 15],⟨areaIndex (1,2,7),true,(24463/200000)⟩⟩,
   .regular ⟨.polynomial 56,[393, 3, 390, 10, 329],⟨areaIndex (2,4,9),true,(125997/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 386, 27, 388, 17],⟨areaIndex (2,3,7),true,(167391/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(167391/1000000)⟩, ⟨areaIndex (2,4,9),true,(125997/1000000)⟩, ⟨areaIndex (1,2,7),true,(24463/200000)⟩,
   ⟨areaIndex (0,2,7),true,(145233/1000000)⟩, ⟨areaIndex (0,1,3),true,(238407/1000000)⟩, ⟨areaIndex (2,5,9),true,(403731/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(546369/1000000)⟩, ⟨areaIndex (1,3,9),true,(322891/1000000)⟩, ⟨areaIndex (1,2,8),true,(362007/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(26847/50000)⟩, ⟨areaIndex (0,2,8),true,(107403/250000)⟩, ⟨areaIndex (0,2,3),true,(101059/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 5,[12, 387, 51, 389, 18],⟨areaIndex (2,4,7),true,(74551/500000)⟩⟩, .regular ⟨.polynomial 60,[390, 28, 6, 388, 19],⟨areaIndex (2,7,9),true,(97419/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 63, 11, 9, 369],⟨areaIndex (0,3,9),true,(60501/250000)⟩⟩, .regular ⟨.polynomial 39,[16, 385, 395, 388, 37],⟨areaIndex (3,5,9),true,(279339/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[413, 387, 409, 399, 23],⟨areaIndex (0,3,4),true,(33027/200000)⟩⟩, .regular ⟨.polynomial 41,[40, 386, 14, 44, 336],⟨areaIndex (0,5,8),true,(50363/200000)⟩⟩,
   .regular ⟨.polynomial 7,[18, 387, 45, 391, 337],⟨areaIndex (4,5,8),true,(54441/500000)⟩⟩, .regular ⟨.polynomial 10,[396, 37, 394, 406, 46, 405, 376],⟨areaIndex (5,7,8),true,(8063/50000)⟩⟩,
   .regular ⟨.polynomial 61,[21, 63, 17, 10, 43, 406, 382],⟨areaIndex (1,5,7),true,(244443/1000000)⟩⟩, .regular ⟨.polynomial 49,[405, 44, 413, 45, 56, 398, 369],⟨areaIndex (0,1,7),true,(16777/125000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 49, 393, 45, 415, 23, 372],⟨areaIndex (0,3,8),true,(96709/500000)⟩⟩, .regular ⟨.polynomial 43,[36, 46, 415, 24, 8, 400, 371],⟨areaIndex (0,3,7),true,(195117/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(195117/1000000)⟩, ⟨areaIndex (0,3,8),true,(96709/500000)⟩, ⟨areaIndex (0,1,7),true,(16777/125000)⟩,
   ⟨areaIndex (1,5,7),true,(244443/1000000)⟩, ⟨areaIndex (5,7,8),true,(8063/50000)⟩, ⟨areaIndex (4,5,8),true,(54441/500000)⟩,
   ⟨areaIndex (0,5,8),true,(50363/200000)⟩, ⟨areaIndex (0,3,4),true,(33027/200000)⟩, ⟨areaIndex (3,5,9),true,(279339/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(60501/250000)⟩, ⟨areaIndex (2,7,9),true,(97419/1000000)⟩, ⟨areaIndex (2,4,7),true,(74551/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 13,[412, 401, 45, 48, 410, 24, 343],⟨areaIndex (1,4,7),true,(138957/1000000)⟩⟩, .regular ⟨.polynomial 57,[427, 62, 19, 418, 60, 6, 383],⟨areaIndex (1,4,8),true,(54729/500000)⟩⟩,
   .regular ⟨.polynomial 63,[25, 7, 27, 419, 49, 397, 386],⟨areaIndex (2,4,8),true,(38221/200000)⟩⟩, .regular ⟨.polynomial 54,[11, 1, 21, 398, 22, 8, 382],⟨areaIndex (4,8,9),true,(58851/500000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 420, 25, 14, 51, 41, 390],⟨areaIndex (5,7,9),true,(43283/200000)⟩⟩, .regular ⟨.polynomial 50,[7, 421, 413],⟨areaIndex (0,1,9),true,(40027/125000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 6, 18],⟨areaIndex (0,2,3),true,(507741/1000000)⟩⟩, .regular ⟨.polynomial 46,[22, 45, 406],⟨areaIndex (0,2,8),true,(430271/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[23, 424, 18],⟨areaIndex (0,2,9),true,(83913/250000)⟩⟩, .regular ⟨.polynomial 18,[10, 15, 402],⟨areaIndex (0,3,5),true,(538233/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[427, 16, 15],⟨areaIndex (0,4,5),true,(453697/1000000)⟩⟩, .regular ⟨.polynomial 20,[25, 421, 23],⟨areaIndex (1,2,3),true,(191353/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(191353/500000)⟩, ⟨areaIndex (0,4,5),true,(453697/1000000)⟩, ⟨areaIndex (0,3,5),true,(538233/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(83913/250000)⟩, ⟨areaIndex (0,2,8),true,(430271/1000000)⟩, ⟨areaIndex (0,2,3),true,(507741/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(40027/125000)⟩, ⟨areaIndex (5,7,9),true,(43283/200000)⟩, ⟨areaIndex (4,8,9),true,(58851/500000)⟩,
   ⟨areaIndex (2,4,8),true,(38221/200000)⟩, ⟨areaIndex (1,4,8),true,(54729/500000)⟩, ⟨areaIndex (1,4,7),true,(138957/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 47,[26, 53, 411],⟨areaIndex (1,2,8),true,(362649/1000000)⟩⟩, .regular ⟨.polynomial 64,[16, 421, 8],⟨areaIndex (1,5,9),true,(276929/500000)⟩⟩,
   .regular ⟨.polynomial 21,[415, 413, 18],⟨areaIndex (2,5,8),true,(17363/50000)⟩⟩, .regular ⟨.polynomial 55,[416, 25, 10],⟨areaIndex (2,5,9),true,(203417/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(191353/500000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (0,2,5),true,(453697/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[42],⟨areaIndex (2,3,4),false,(285281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[406, 427, 435, 21, 26, 431, 413],⟨areaIndex (3,4,7),true,(58437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[406, 32, 20, 35, 437, 17, 415],⟨areaIndex (4,7,8),true,(23071/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[406, 31, 437, 36, 22, 61, 57],⟨areaIndex (3,7,8),true,(41691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[405, 27, 28, 439, 38, 434, 433],⟨areaIndex (1,3,8),true,(45843/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[406, 28, 29, 440, 25, 22, 26],⟨areaIndex (1,7,8),true,(74483/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(74483/500000)⟩, ⟨areaIndex (1,3,8),true,(45843/200000)⟩, ⟨areaIndex (3,7,8),true,(41691/250000)⟩,
   ⟨areaIndex (4,7,8),true,(23071/200000)⟩, ⟨areaIndex (3,4,7),true,(58437/500000)⟩, ⟨areaIndex (2,3,4),false,(285281/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(453697/1000000)⟩, ⟨areaIndex (1,2,5),true,(191353/500000)⟩, ⟨areaIndex (2,5,9),true,(203417/500000)⟩,
   ⟨areaIndex (2,5,8),true,(17363/50000)⟩, ⟨areaIndex (1,5,9),true,(276929/500000)⟩, ⟨areaIndex (1,2,8),true,(362649/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[407, 29, 30, 441, 17, 431, 49],⟨areaIndex (2,3,8),true,(401/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[408, 30, 31, 442, 16, 38, 9],⟨areaIndex (2,8,9),true,(94539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[407, 38, 436, 40, 60, 18, 27],⟨areaIndex (0,7,8),true,(96899/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[407, 38, 26, 41, 46, 431, 421],⟨areaIndex (3,7,9),true,(68589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[405, 33, 60, 26, 47, 422, 36],⟨areaIndex (3,8,9),true,(144529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[372, 422, 14, 4, 457, 45, 455],⟨areaIndex (0,1,8),true,(148671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[373, 423, 15, 5, 12, 20],⟨areaIndex (0,5,8),true,(252591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[374, 424, 16, 6, 14, 442],⟨areaIndex (1,5,8),true,(55879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[375, 425, 17, 7, 439, 406],⟨areaIndex (2,4,8),false,(204159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[376, 426, 18, 8, 376],⟨areaIndex (2,5,8),false,(4507/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 38, 433, 435, 16, 26],⟨areaIndex (0,2,7),true,(72961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 39, 434, 436, 18, 22],⟨areaIndex (1,2,7),true,(769/6250)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(769/6250)⟩, ⟨areaIndex (0,2,7),true,(72961/500000)⟩, ⟨areaIndex (2,5,8),false,(4507/8000)⟩,
   ⟨areaIndex (2,4,8),false,(204159/500000)⟩, ⟨areaIndex (1,5,8),true,(55879/200000)⟩, ⟨areaIndex (0,5,8),true,(252591/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(148671/1000000)⟩, ⟨areaIndex (3,8,9),true,(144529/1000000)⟩, ⟨areaIndex (3,7,9),true,(68589/500000)⟩,
   ⟨areaIndex (0,7,8),true,(96899/500000)⟩, ⟨areaIndex (2,8,9),true,(94539/500000)⟩, ⟨areaIndex (2,3,8),true,(401/1600)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 40, 435, 437, 61, 11],⟨areaIndex (2,3,7),true,(83877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[3, 41, 436, 438, 21, 11],⟨areaIndex (2,7,9),true,(98371/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[437, 16],⟨areaIndex (2,3,5),true,(383307/500000)⟩⟩, .regular ⟨.polynomial 29,[438, 18],⟨areaIndex (2,4,5),true,(143041/200000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 40, 3],⟨areaIndex (0,2,3),true,(508793/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 14, 440],⟨areaIndex (0,2,8),true,(5409/12500)⟩⟩,
   .regular ⟨.polynomial 32,[43, 11, 435],⟨areaIndex (0,3,5),true,(539009/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 19, 442],⟨areaIndex (1,2,8),true,(182503/500000)⟩⟩,
   .regular ⟨.polynomial 34,[454, 452, 16],⟨areaIndex (1,3,9),true,(161589/500000)⟩⟩, .regular ⟨.polynomial 59,[446, 7, 40],⟨areaIndex (2,5,9),true,(203893/500000)⟩⟩,
   .regular ⟨.polynomial 2,[472, 1, 40, 457, 422],⟨areaIndex (0,1,3),true,(239379/1000000)⟩⟩, .regular ⟨.polynomial 53,[29, 446, 5, 448, 13],⟨areaIndex (0,2,7),true,(73163/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(73163/500000)⟩, ⟨areaIndex (0,1,3),true,(239379/1000000)⟩, ⟨areaIndex (2,5,9),true,(203893/500000)⟩,
   ⟨areaIndex (1,3,9),true,(161589/500000)⟩, ⟨areaIndex (1,2,8),true,(182503/500000)⟩, ⟨areaIndex (0,3,5),true,(539009/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(5409/12500)⟩, ⟨areaIndex (0,2,3),true,(508793/1000000)⟩, ⟨areaIndex (2,4,5),true,(143041/200000)⟩,
   ⟨areaIndex (2,3,5),true,(383307/500000)⟩, ⟨areaIndex (2,7,9),true,(98371/1000000)⟩, ⟨areaIndex (2,3,7),true,(83877/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 37,[31, 447, 4, 449, 14],⟨areaIndex (1,2,7),true,(123429/1000000)⟩⟩, .regular ⟨.polynomial 56,[456, 3, 453, 9, 392],⟨areaIndex (2,4,9),true,(7911/62500)⟩⟩,
   .regular ⟨.polynomial 4,[11, 449, 25, 451, 16],⟨areaIndex (2,3,7),true,(83961/500000)⟩⟩, .regular ⟨.polynomial 5,[11, 450, 48, 452, 17],⟨areaIndex (2,4,7),true,(14961/100000)⟩⟩,
   .regular ⟨.polynomial 60,[453, 26, 6, 451, 18],⟨areaIndex (2,7,9),true,(3079/31250)⟩⟩, .regular ⟨.polynomial 48,[6, 61, 10, 8, 432],⟨areaIndex (0,3,9),true,(3804/15625)⟩⟩,
   .regular ⟨.polynomial 39,[15, 448, 458, 451, 35],⟨areaIndex (3,5,9),true,(280229/1000000)⟩⟩, .regular ⟨.polynomial 40,[476, 450, 472, 462, 22],⟨areaIndex (0,3,4),true,(16517/100000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 449, 13, 41, 399],⟨areaIndex (0,5,8),true,(31611/125000)⟩⟩, .regular ⟨.polynomial 7,[17, 450, 42, 454, 400],⟨areaIndex (4,5,8),true,(5447/50000)⟩⟩,
   .regular ⟨.polynomial 10,[459, 35, 457, 469, 43, 468, 439],⟨areaIndex (5,7,8),true,(80653/500000)⟩⟩, .regular ⟨.polynomial 61,[20, 61, 16, 10, 41, 469, 445],⟨areaIndex (1,5,7),true,(49429/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(49429/200000)⟩, ⟨areaIndex (5,7,8),true,(80653/500000)⟩, ⟨areaIndex (4,5,8),true,(5447/50000)⟩,
   ⟨areaIndex (0,5,8),true,(31611/125000)⟩, ⟨areaIndex (0,3,4),true,(16517/100000)⟩, ⟨areaIndex (3,5,9),true,(280229/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(3804/15625)⟩, ⟨areaIndex (2,7,9),true,(3079/31250)⟩, ⟨areaIndex (2,4,7),true,(14961/100000)⟩,
   ⟨areaIndex (2,3,7),true,(83961/500000)⟩, ⟨areaIndex (2,4,9),true,(7911/62500)⟩, ⟨areaIndex (1,2,7),true,(123429/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 49,[468, 42, 476, 43, 54, 461, 432],⟨areaIndex (0,1,7),true,(134969/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 46, 456, 43, 478, 22, 435],⟨areaIndex (0,3,8),true,(38759/200000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 44, 478, 23, 8, 463, 434],⟨areaIndex (0,3,7),true,(195961/1000000)⟩⟩, .regular ⟨.polynomial 13,[475, 464, 43, 46, 473, 23, 406],⟨areaIndex (1,4,7),true,(871/6250)⟩⟩,
   .regular ⟨.polynomial 57,[490, 60, 50, 481, 58, 6, 446],⟨areaIndex (1,4,8),true,(22119/200000)⟩⟩, .regular ⟨.polynomial 63,[24, 7, 26, 482, 47, 460, 449],⟨areaIndex (2,4,8),true,(191921/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 482, 23, 13, 48, 38, 452],⟨areaIndex (5,7,9),true,(217977/1000000)⟩⟩, .regular ⟨.polynomial 50,[6, 483, 475],⟨areaIndex (0,1,9),true,(320969/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 5, 17],⟨areaIndex (0,2,3),true,(510209/1000000)⟩⟩, .regular ⟨.polynomial 46,[21, 42, 468],⟨areaIndex (0,2,8),true,(108281/250000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 486, 17],⟨areaIndex (0,2,9),true,(168927/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 14, 464],⟨areaIndex (0,3,5),true,(539683/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(539683/1000000)⟩, ⟨areaIndex (0,2,9),true,(168927/500000)⟩, ⟨areaIndex (0,2,8),true,(108281/250000)⟩,
   ⟨areaIndex (0,2,3),true,(510209/1000000)⟩, ⟨areaIndex (0,1,9),true,(320969/1000000)⟩, ⟨areaIndex (5,7,9),true,(217977/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(191921/1000000)⟩, ⟨areaIndex (1,4,8),true,(22119/200000)⟩, ⟨areaIndex (1,4,7),true,(871/6250)⟩,
   ⟨areaIndex (0,3,7),true,(195961/1000000)⟩, ⟨areaIndex (0,3,8),true,(38759/200000)⟩, ⟨areaIndex (0,1,7),true,(134969/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 19,[489, 15, 14],⟨areaIndex (0,4,5),true,(113707/250000)⟩⟩, .regular ⟨.polynomial 20,[24, 483, 22],⟨areaIndex (1,2,3),true,(384351/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[25, 50, 473],⟨areaIndex (1,2,8),true,(73079/200000)⟩⟩, .regular ⟨.polynomial 21,[476, 474, 16],⟨areaIndex (2,5,8),true,(173653/500000)⟩⟩,
   .regular ⟨.polynomial 55,[477, 23, 9],⟨areaIndex (2,5,9),true,(81901/200000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(384351/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(113707/250000)⟩⟩, .regular ⟨.polynomial 27,[39],⟨areaIndex (2,3,4),false,(56959/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[467, 488, 496, 19, 24, 492, 474],⟨areaIndex (3,4,7),true,(1461/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[467, 30, 18, 33, 498, 15, 476],⟨areaIndex (4,7,8),true,(115639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[467, 29, 498, 34, 20, 57, 53],⟨areaIndex (3,7,8),true,(33483/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[466, 25, 26, 500, 36, 495, 494],⟨areaIndex (1,3,8),true,(229357/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(229357/1000000)⟩, ⟨areaIndex (3,7,8),true,(33483/200000)⟩, ⟨areaIndex (4,7,8),true,(115639/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(1461/12500)⟩, ⟨areaIndex (2,3,4),false,(56959/200000)⟩, ⟨areaIndex (0,2,5),true,(113707/250000)⟩,
   ⟨areaIndex (1,2,5),true,(384351/1000000)⟩, ⟨areaIndex (2,5,9),true,(81901/200000)⟩, ⟨areaIndex (2,5,8),true,(173653/500000)⟩,
   ⟨areaIndex (1,2,8),true,(73079/200000)⟩, ⟨areaIndex (1,2,3),true,(384351/1000000)⟩, ⟨areaIndex (0,4,5),true,(113707/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[467, 26, 27, 501, 23, 20, 24],⟨areaIndex (1,7,8),true,(29969/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[468, 27, 28, 502, 16, 492, 46],⟨areaIndex (2,3,8),true,(125561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[469, 28, 29, 503, 15, 36, 9],⟨areaIndex (2,8,9),true,(190151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[468, 36, 497, 38, 57, 17, 25],⟨areaIndex (0,7,8),true,(97407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[468, 36, 24, 39, 43, 492, 482],⟨areaIndex (3,7,9),true,(17173/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[466, 31, 57, 24, 44, 483, 34],⟨areaIndex (3,8,9),true,(36233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[433, 483, 14, 4, 518, 43, 516],⟨areaIndex (0,1,8),true,(149051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[434, 484, 15, 5, 12, 19],⟨areaIndex (0,5,8),true,(25329/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[435, 485, 16, 6, 499, 466],⟨areaIndex (2,4,8),false,(408267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[436, 486, 17, 7, 436],⟨areaIndex (2,5,8),false,(281439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 35, 493, 495, 15, 24],⟨areaIndex (0,2,7),true,(146709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 36, 494, 496, 17, 20],⟨areaIndex (1,2,7),true,(61937/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(61937/500000)⟩, ⟨areaIndex (0,2,7),true,(146709/1000000)⟩, ⟨areaIndex (2,5,8),false,(281439/500000)⟩,
   ⟨areaIndex (2,4,8),false,(408267/1000000)⟩, ⟨areaIndex (0,5,8),true,(25329/100000)⟩, ⟨areaIndex (0,1,8),true,(149051/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(36233/250000)⟩, ⟨areaIndex (3,7,9),true,(17173/125000)⟩, ⟨areaIndex (0,7,8),true,(97407/500000)⟩,
   ⟨areaIndex (2,8,9),true,(190151/1000000)⟩, ⟨areaIndex (2,3,8),true,(125561/500000)⟩, ⟨areaIndex (1,7,8),true,(29969/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 37, 495, 497, 57, 10],⟨areaIndex (2,3,7),true,(21019/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[3, 38, 496, 498, 20, 10],⟨areaIndex (2,7,9),true,(24769/250000)⟩⟩,
   .regular ⟨.polynomial 28,[497, 15],⟨areaIndex (2,3,5),true,(153453/200000)⟩⟩, .regular ⟨.polynomial 29,[498, 17],⟨areaIndex (2,4,5),true,(715489/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 37, 3],⟨areaIndex (0,2,3),true,(255411/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 13, 500],⟨areaIndex (0,2,8),true,(434523/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[40, 10, 495],⟨areaIndex (0,3,5),true,(108017/200000)⟩⟩, .regular ⟨.polynomial 33,[7, 18, 502],⟨areaIndex (1,2,8),true,(366719/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[514, 512, 15],⟨areaIndex (1,3,9),true,(40423/125000)⟩⟩, .regular ⟨.polynomial 59,[506, 7, 38],⟨areaIndex (2,5,9),true,(410053/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[532, 1, 38, 517, 482],⟨areaIndex (0,1,3),true,(14993/62500)⟩⟩, .regular ⟨.polynomial 53,[28, 506, 5, 508, 13],⟨areaIndex (0,2,7),true,(7347/50000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(7347/50000)⟩, ⟨areaIndex (0,1,3),true,(14993/62500)⟩, ⟨areaIndex (2,5,9),true,(410053/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(40423/125000)⟩, ⟨areaIndex (1,2,8),true,(366719/1000000)⟩, ⟨areaIndex (0,3,5),true,(108017/200000)⟩,
   ⟨areaIndex (0,2,8),true,(434523/1000000)⟩, ⟨areaIndex (0,2,3),true,(255411/500000)⟩, ⟨areaIndex (2,4,5),true,(715489/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(153453/200000)⟩, ⟨areaIndex (2,7,9),true,(24769/250000)⟩, ⟨areaIndex (2,3,7),true,(21019/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 37,[30, 507, 4, 509, 14],⟨areaIndex (1,2,7),true,(124093/1000000)⟩⟩, .regular ⟨.polynomial 56,[516, 3, 513, 9, 452],⟨areaIndex (2,4,9),true,(63451/500000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 509, 24, 511, 16],⟨areaIndex (2,3,7),true,(8413/50000)⟩⟩, .regular ⟨.polynomial 5,[11, 510, 45, 512, 17],⟨areaIndex (2,4,7),true,(37481/250000)⟩⟩,
   .regular ⟨.polynomial 60,[513, 25, 6, 511, 18],⟨areaIndex (2,7,9),true,(99167/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 58, 10, 8, 492],⟨areaIndex (0,3,9),true,(244279/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 508, 518, 511, 34],⟨areaIndex (3,5,9),true,(7023/25000)⟩⟩, .regular ⟨.polynomial 40,[536, 510, 532, 522, 22],⟨areaIndex (0,3,4),true,(16519/100000)⟩⟩,
   .regular ⟨.polynomial 41,[37, 509, 13, 40, 459],⟨areaIndex (0,5,8),true,(63361/250000)⟩⟩, .regular ⟨.polynomial 7,[17, 510, 41, 514, 460],⟨areaIndex (4,5,8),true,(54487/500000)⟩⟩,
   .regular ⟨.polynomial 10,[519, 34, 517, 529, 42, 528, 499],⟨areaIndex (5,7,8),true,(161331/1000000)⟩⟩, .regular ⟨.polynomial 61,[20, 58, 16, 10, 40, 529, 505],⟨areaIndex (1,5,7),true,(248619/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(248619/1000000)⟩, ⟨areaIndex (5,7,8),true,(161331/1000000)⟩, ⟨areaIndex (4,5,8),true,(54487/500000)⟩,
   ⟨areaIndex (0,5,8),true,(63361/250000)⟩, ⟨areaIndex (0,3,4),true,(16519/100000)⟩, ⟨areaIndex (3,5,9),true,(7023/25000)⟩,
   ⟨areaIndex (0,3,9),true,(244279/1000000)⟩, ⟨areaIndex (2,7,9),true,(99167/1000000)⟩, ⟨areaIndex (2,4,7),true,(37481/250000)⟩,
   ⟨areaIndex (2,3,7),true,(8413/50000)⟩, ⟨areaIndex (2,4,9),true,(63451/500000)⟩, ⟨areaIndex (1,2,7),true,(124093/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 49,[528, 41, 536, 42, 52, 521, 492],⟨areaIndex (0,1,7),true,(135381/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 45, 516, 42, 538, 22, 495],⟨areaIndex (0,3,8),true,(97/500)⟩⟩,
   .regular ⟨.polynomial 43,[33, 43, 538, 23, 8, 523, 494],⟨areaIndex (0,3,7),true,(98223/500000)⟩⟩, .regular ⟨.polynomial 13,[535, 524, 42, 45, 533, 23, 466],⟨areaIndex (1,4,7),true,(34901/250000)⟩⟩,
   .regular ⟨.polynomial 63,[23, 6, 25, 541, 45, 519, 508],⟨areaIndex (2,4,8),true,(9619/50000)⟩⟩, .regular ⟨.polynomial 45,[26, 541, 22, 12, 46, 36, 511],⟨areaIndex (5,7,9),true,(43773/200000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 542, 534],⟨areaIndex (0,1,9),true,(321381/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 4, 16],⟨areaIndex (0,2,3),true,(255823/500000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 40, 527],⟨areaIndex (0,2,8),true,(217377/500000)⟩⟩, .regular ⟨.polynomial 58,[21, 545, 16],⟨areaIndex (0,2,9),true,(339107/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 13, 523],⟨areaIndex (0,3,5),true,(135111/250000)⟩⟩, .regular ⟨.polynomial 19,[548, 14, 13],⟨areaIndex (0,4,5),true,(227709/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(227709/500000)⟩, ⟨areaIndex (0,3,5),true,(135111/250000)⟩, ⟨areaIndex (0,2,9),true,(339107/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(217377/500000)⟩, ⟨areaIndex (0,2,3),true,(255823/500000)⟩, ⟨areaIndex (0,1,9),true,(321381/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(43773/200000)⟩, ⟨areaIndex (2,4,8),true,(9619/50000)⟩, ⟨areaIndex (1,4,7),true,(34901/250000)⟩,
   ⟨areaIndex (0,3,7),true,(98223/500000)⟩, ⟨areaIndex (0,3,8),true,(97/500)⟩, ⟨areaIndex (0,1,7),true,(135381/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 20,[23, 542, 21],⟨areaIndex (1,2,3),true,(385353/1000000)⟩⟩, .regular ⟨.polynomial 47,[24, 48, 532],⟨areaIndex (1,2,8),true,(183469/500000)⟩⟩,
   .regular ⟨.polynomial 21,[535, 533, 15],⟨areaIndex (2,5,8),true,(347331/1000000)⟩⟩, .regular ⟨.polynomial 55,[536, 22, 9],⟨areaIndex (2,5,9),true,(51379/125000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(385353/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(227709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[524, 27, 15, 30, 555, 13, 533],⟨areaIndex (4,7,8),true,(579/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[524, 26, 555, 31, 17, 53, 49],⟨areaIndex (3,7,8),true,(3357/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[523, 22, 23, 557, 33, 552, 551],⟨areaIndex (1,3,8),true,(28679/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[524, 23, 24, 558, 20, 17, 21],⟨areaIndex (1,7,8),true,(150333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[525, 24, 25, 559, 14, 549, 43],⟨areaIndex (2,3,8),true,(251419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[526, 25, 26, 560, 13, 33, 7],⟨areaIndex (2,8,9),true,(190761/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(190761/1000000)⟩, ⟨areaIndex (2,3,8),true,(251419/1000000)⟩, ⟨areaIndex (1,7,8),true,(150333/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(28679/125000)⟩, ⟨areaIndex (3,7,8),true,(3357/20000)⟩, ⟨areaIndex (4,7,8),true,(579/5000)⟩,
   ⟨areaIndex (0,2,5),true,(227709/500000)⟩, ⟨areaIndex (1,2,5),true,(385353/1000000)⟩, ⟨areaIndex (2,5,9),true,(51379/125000)⟩,
   ⟨areaIndex (2,5,8),true,(347331/1000000)⟩, ⟨areaIndex (1,2,8),true,(183469/500000)⟩, ⟨areaIndex (1,2,3),true,(385353/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[525, 33, 554, 35, 53, 15, 22],⟨areaIndex (0,7,8),true,(97687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[525, 33, 21, 36, 40, 549, 539],⟨areaIndex (3,7,9),true,(137517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[489, 539, 11, 3, 8, 15],⟨areaIndex (0,5,8),true,(31707/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[490, 540, 12, 4, 554, 521],⟨areaIndex (2,4,8),false,(408239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[491, 541, 13, 5, 491],⟨areaIndex (2,5,8),false,(562581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 30, 548, 550, 11, 20],⟨areaIndex (0,2,7),true,(147153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 31, 549, 551, 13, 16],⟨areaIndex (1,2,7),true,(3109/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 32, 550, 552, 52, 8],⟨areaIndex (2,3,7),true,(84199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[3, 33, 551, 553, 16, 8],⟨areaIndex (2,7,9),true,(49741/500000)⟩⟩, .regular ⟨.polynomial 28,[552, 13],⟨areaIndex (2,3,5),true,(7677/10000)⟩⟩,
   .regular ⟨.polynomial 29,[553, 15],⟨areaIndex (2,4,5),true,(14313/20000)⟩⟩, .regular ⟨.polynomial 62,[5, 32, 3],⟨areaIndex (0,2,3),true,(511997/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(511997/1000000)⟩, ⟨areaIndex (2,4,5),true,(14313/20000)⟩, ⟨areaIndex (2,3,5),true,(7677/10000)⟩,
   ⟨areaIndex (2,7,9),true,(49741/500000)⟩, ⟨areaIndex (2,3,7),true,(84199/500000)⟩, ⟨areaIndex (1,2,7),true,(3109/25000)⟩,
   ⟨areaIndex (0,2,7),true,(147153/1000000)⟩, ⟨areaIndex (2,5,8),false,(562581/1000000)⟩, ⟨areaIndex (2,4,8),false,(408239/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(31707/125000)⟩, ⟨areaIndex (3,7,9),true,(137517/1000000)⟩, ⟨areaIndex (0,7,8),true,(97687/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 31,[6, 11, 555],⟨areaIndex (0,2,8),true,(435527/1000000)⟩⟩, .regular ⟨.polynomial 32,[35, 10, 550],⟨areaIndex (0,3,5),true,(33791/62500)⟩⟩,
   .regular ⟨.polynomial 33,[7, 16, 557],⟨areaIndex (1,2,8),true,(367693/1000000)⟩⟩, .regular ⟨.polynomial 34,[569, 567, 13],⟨areaIndex (1,3,9),true,(323517/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[561, 7, 34],⟨areaIndex (2,5,9),true,(411347/1000000)⟩⟩, .regular ⟨.polynomial 2,[587, 1, 34, 572, 537],⟨areaIndex (0,1,3),true,(240169/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 561, 5, 563, 13],⟨areaIndex (0,2,7),true,(147281/1000000)⟩⟩, .regular ⟨.polynomial 37,[26, 562, 4, 564, 14],⟨areaIndex (1,2,7),true,(24897/200000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 563, 21, 565, 15],⟨areaIndex (2,3,7),true,(16847/100000)⟩⟩, .regular ⟨.polynomial 60,[566, 21, 4, 564, 16],⟨areaIndex (2,7,9),true,(49767/500000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 51, 8, 6, 545],⟨areaIndex (0,3,9),true,(48957/200000)⟩⟩, .regular ⟨.polynomial 40,[588, 562, 584, 574, 19],⟨areaIndex (0,3,4),true,(82601/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(82601/500000)⟩, ⟨areaIndex (0,3,9),true,(48957/200000)⟩, ⟨areaIndex (2,7,9),true,(49767/500000)⟩,
   ⟨areaIndex (2,3,7),true,(16847/100000)⟩, ⟨areaIndex (1,2,7),true,(24897/200000)⟩, ⟨areaIndex (0,2,7),true,(147281/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(240169/1000000)⟩, ⟨areaIndex (2,5,9),true,(411347/1000000)⟩, ⟨areaIndex (1,3,9),true,(323517/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(367693/1000000)⟩, ⟨areaIndex (0,3,5),true,(33791/62500)⟩, ⟨areaIndex (0,2,8),true,(435527/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 41,[30, 561, 10, 33, 511],⟨areaIndex (0,5,8),true,(126869/500000)⟩⟩, .regular ⟨.polynomial 7,[14, 562, 34, 566, 512],⟨areaIndex (4,5,8),true,(108993/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[571, 29, 569, 581, 35, 580, 551],⟨areaIndex (5,7,8),true,(32269/200000)⟩⟩, .regular ⟨.polynomial 49,[579, 33, 587, 34, 44, 572, 543],⟨areaIndex (0,1,7),true,(27123/200000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 37, 567, 34, 589, 18, 546],⟨areaIndex (0,3,8),true,(194117/1000000)⟩⟩, .regular ⟨.polynomial 43,[27, 35, 589, 19, 6, 574, 545],⟨areaIndex (0,3,7),true,(196733/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[18, 4, 20, 591, 36, 569, 558],⟨areaIndex (2,4,8),true,(38529/200000)⟩⟩, .regular ⟨.polynomial 50,[3, 591, 583],⟨areaIndex (0,1,9),true,(64323/200000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 2, 11],⟨areaIndex (0,2,3),true,(128121/250000)⟩⟩, .regular ⟨.polynomial 46,[14, 32, 576],⟨areaIndex (0,2,8),true,(87131/200000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 594, 12],⟨areaIndex (0,2,9),true,(67963/200000)⟩⟩, .regular ⟨.polynomial 18,[6, 10, 572],⟨areaIndex (0,3,5),true,(108171/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(108171/200000)⟩, ⟨areaIndex (0,2,9),true,(67963/200000)⟩, ⟨areaIndex (0,2,8),true,(87131/200000)⟩,
   ⟨areaIndex (0,2,3),true,(128121/250000)⟩, ⟨areaIndex (0,1,9),true,(64323/200000)⟩, ⟨areaIndex (2,4,8),true,(38529/200000)⟩,
   ⟨areaIndex (0,3,7),true,(196733/1000000)⟩, ⟨areaIndex (0,3,8),true,(194117/1000000)⟩, ⟨areaIndex (0,1,7),true,(27123/200000)⟩,
   ⟨areaIndex (5,7,8),true,(32269/200000)⟩, ⟨areaIndex (4,5,8),true,(108993/1000000)⟩, ⟨areaIndex (0,5,8),true,(126869/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 19,[597, 11, 10],⟨areaIndex (0,4,5),true,(455731/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 591, 16],⟨areaIndex (1,2,3),true,(77191/200000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 40, 581],⟨areaIndex (1,2,8),true,(183909/500000)⟩⟩, .regular ⟨.polynomial 21,[584, 582, 12],⟨areaIndex (2,5,8),true,(69469/200000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(77191/200000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(455731/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[32],⟨areaIndex (3,4,5),false,(2323/10000)⟩⟩, .regular ⟨.polynomial 27,[32],⟨areaIndex (2,3,4),false,(5687/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[571, 18, 19, 605, 11, 595, 34],⟨areaIndex (2,3,8),true,(251599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[532, 582, 5, 0, 3, 9],⟨areaIndex (0,5,8),true,(126927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[533, 583, 6, 1, 5, 601],⟨areaIndex (1,5,8),true,(279787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[534, 584, 7, 2, 534],⟨areaIndex (2,5,8),false,(562401/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(562401/1000000)⟩, ⟨areaIndex (1,5,8),true,(279787/1000000)⟩, ⟨areaIndex (0,5,8),true,(126927/500000)⟩,
   ⟨areaIndex (2,3,8),true,(251599/1000000)⟩, ⟨areaIndex (2,3,4),false,(5687/20000)⟩, ⟨areaIndex (3,4,5),false,(2323/10000)⟩,
   ⟨areaIndex (0,2,5),true,(455731/1000000)⟩, ⟨areaIndex (1,2,5),true,(77191/200000)⟩, ⟨areaIndex (2,5,8),true,(69469/200000)⟩,
   ⟨areaIndex (1,2,8),true,(183909/500000)⟩, ⟨areaIndex (1,2,3),true,(77191/200000)⟩, ⟨areaIndex (0,4,5),true,(455731/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[535, 585, 8, 3, 37, 589],⟨areaIndex (4,5,8),true,(21799/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[1, 22, 592, 594, 7, 15],⟨areaIndex (0,2,7),true,(147401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 23, 593, 595, 9, 11],⟨areaIndex (1,2,7),true,(24929/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 24, 594, 596, 40, 20],⟨areaIndex (2,4,7),true,(150197/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(150197/1000000)⟩, ⟨areaIndex (1,2,7),true,(24929/200000)⟩, ⟨areaIndex (0,2,7),true,(147401/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(21799/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(64323/200000)⟩,
   ⟨areaIndex (0,2,5),true,(455731/1000000)⟩, ⟨areaIndex (0,2,7),true,(147401/1000000)⟩, ⟨areaIndex (0,2,8),true,(87131/200000)⟩,
   ⟨areaIndex (0,2,9),true,(67963/200000)⟩, ⟨areaIndex (0,3,5),true,(108171/200000)⟩, ⟨areaIndex (0,3,9),true,(48957/200000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(126927/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(24929/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(323517/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(279787/1000000)⟩, ⟨areaIndex (2,3,4),false,(5687/20000)⟩, ⟨areaIndex (2,3,5),true,(7677/10000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(14313/20000)⟩, ⟨areaIndex (2,4,7),true,(150197/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(69469/200000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(2323/10000)⟩, ⟨areaIndex (4,5,8),true,(21799/200000)⟩]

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
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmppmStage0
