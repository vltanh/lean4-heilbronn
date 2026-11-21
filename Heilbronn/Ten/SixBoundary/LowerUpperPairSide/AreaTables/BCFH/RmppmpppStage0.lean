module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpppStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(79696023583/100000000000)⟩, ⟨areaIndex (2,5,8),false,(15702641789/25000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(943571413/1000000000)⟩, ⟨areaIndex (2,3,4),false,(393241/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(25812430317/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(321610436309/500000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(107029540391/125000000000)⟩,
   ⟨areaIndex (0,1,4),false,(493452411/781250000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(20303976417/100000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(153904351629/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(53392635591/125000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(156813675337/250000000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(131087702599/1000000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(17970459609/125000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(606759/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(207434006141/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(20719254279/125000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (393241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (25812430317/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (321610436309/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (107029540391/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (20303976417/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (53392635591/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (131087702599/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (17970459609/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 2 1 3 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 1 4 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 1 3 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 2 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 2 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 2 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 7 0 2 4 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 7 0 2 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 2 3 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 5 0 3 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 5 0 2 4 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 8 0 1 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[(0,2,4),(0,2,9)]), ((-1023/1000),[(0,2,4)]), ((-1023/1000),[(0,4,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 0 4 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 5 1 3 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 1 3 7 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 1 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,2,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,2,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,2,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,5,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (4,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,5,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (4,5,7) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 4 7 2 3 5 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 7 9 0 1 2 4

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,2,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 5 1 3 4 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 4 8 0 2 3 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 7 9 0 1 2 3

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (1,3,5) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 7 2 3 4 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 5 0 3 7 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 4 8 2 3 5 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 4 9 0 2 3 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,3,5,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (2,4,5,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def terms77 : SignedPoly := [((-1),[(0,3,9),(3,7,9)]), ((1042441/1000000),[(0,3,9)]), ((-1042441/1000000),[(0,3,7)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 0)
        (c := 1) (d := 7) (e := 9) (by decide +kernel)
      have he0 := box_seed hbox hs (0,1,3) true true
          [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((413/1000) : ℝ)^2 ≤ sarea (W 3) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 7) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (413/1000)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation78 : Relation := .fan (0,2,4) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,2,9) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨7,1,2,3,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 0 3 1 2 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 1 8 2 3 5 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 1 9 2 5 7 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 2 5 1 3 4 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨1,2,3,7,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨3,0,1,7,9⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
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
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   clause77_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 26, 20],⟨areaIndex (2,3,8),false,(142893/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 27, 20],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 47, 56, 52, 17],⟨areaIndex (0,2,5),true,(130419/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 33, 42, 35, 11],⟨areaIndex (2,5,9),true,(148283/500000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 0, 34, 33, 7],⟨areaIndex (2,4,9),true,(52811/500000)⟩⟩, .regular ⟨.polynomial 5,[37, 30, 36, 32, 6],⟨areaIndex (2,3,7),true,(15693/125000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 31, 34, 33, 7],⟨areaIndex (2,4,7),true,(58263/500000)⟩⟩, .regular ⟨.polynomial 7,[58, 28, 53, 37, 11],⟨areaIndex (0,3,9),true,(66057/500000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 29, 46, 38, 12],⟨areaIndex (1,3,9),true,(104527/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 30, 39, 32, 13],⟨areaIndex (3,5,9),true,(93061/500000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 30, 47, 36, 13],⟨areaIndex (1,5,8),true,(19839/100000)⟩⟩, .regular ⟨.polynomial 11,[40, 31, 37, 34, 14],⟨areaIndex (4,5,8),true,(959/10000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(959/10000)⟩, ⟨areaIndex (1,5,8),true,(19839/100000)⟩, ⟨areaIndex (3,5,9),true,(93061/500000)⟩,
   ⟨areaIndex (1,3,9),true,(104527/1000000)⟩, ⟨areaIndex (0,3,9),true,(66057/500000)⟩, ⟨areaIndex (2,4,7),true,(58263/500000)⟩,
   ⟨areaIndex (2,3,7),true,(15693/125000)⟩, ⟨areaIndex (2,4,9),true,(52811/500000)⟩, ⟨areaIndex (2,5,9),true,(148283/500000)⟩,
   ⟨areaIndex (0,2,5),true,(130419/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(142893/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 0, 56, 38, 10],⟨areaIndex (0,5,8),true,(4137/40000)⟩⟩, .regular ⟨.polynomial 13,[51, 60, 34, 70, 4, 63, 27],⟨areaIndex (1,4,9),true,(429/3125)⟩⟩,
   .regular ⟨.polynomial 14,[31, 71, 48, 64, 0, 63, 25],⟨areaIndex (1,4,7),true,(121023/1000000)⟩⟩, .regular ⟨.polynomial 15,[52, 59, 35, 70, 4, 61, 24],⟨areaIndex (1,3,8),true,(4119/31250)⟩⟩,
   .regular ⟨.polynomial 16,[48, 60, 36, 66, 42, 62, 15],⟨areaIndex (0,4,5),true,(14091/50000)⟩⟩, .regular ⟨.polynomial 17,[7, 67, 13, 63, 47, 0, 20],⟨areaIndex (0,4,9),true,(96323/500000)⟩⟩,
   .regular ⟨.polynomial 18,[45, 2, 43, 55, 44, 54, 26],⟨areaIndex (5,7,8),true,(69553/500000)⟩⟩, .regular ⟨.polynomial 19,[48, 72, 2, 60, 16, 4, 32],⟨areaIndex (1,5,7),true,(24169/200000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 54, 15, 73, 2, 61, 31],⟨areaIndex (1,4,7),true,(130853/1000000)⟩⟩, .regular ⟨.polynomial 21,[53, 55, 11, 62, 51, 1, 21],⟨areaIndex (1,3,7),true,(58403/500000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 48, 44, 19, 66, 54, 24],⟨areaIndex (0,3,8),true,(33117/250000)⟩⟩, .regular ⟨.polynomial 23,[73, 43, 67, 55, 71, 46, 33],⟨areaIndex (2,4,8),true,(6677/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(6677/40000)⟩, ⟨areaIndex (0,3,8),true,(33117/250000)⟩, ⟨areaIndex (1,3,7),true,(58403/500000)⟩,
   ⟨areaIndex (1,4,7),true,(130853/1000000)⟩, ⟨areaIndex (1,5,7),true,(24169/200000)⟩, ⟨areaIndex (5,7,8),true,(69553/500000)⟩,
   ⟨areaIndex (0,4,9),true,(96323/500000)⟩, ⟨areaIndex (0,4,5),true,(14091/50000)⟩, ⟨areaIndex (1,3,8),true,(4119/31250)⟩,
   ⟨areaIndex (1,4,7),true,(121023/1000000)⟩, ⟨areaIndex (1,4,9),true,(429/3125)⟩, ⟨areaIndex (0,5,8),true,(4137/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[80, 12, 61, 68, 78, 46, 34],⟨areaIndex (1,4,8),true,(18953/200000)⟩⟩, .regular ⟨.polynomial 25,[2, 12, 45],⟨areaIndex (0,3,5),true,(328893/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[70, 13, 14],⟨areaIndex (0,4,5),true,(11693/40000)⟩⟩, .regular ⟨.polynomial 27,[68, 5, 21],⟨areaIndex (1,2,3),true,(6707/20000)⟩⟩,
   .regular ⟨.polynomial 28,[55, 53, 9],⟨areaIndex (2,5,8),true,(162553/500000)⟩⟩, .support 29 ⟨areaIndex (0,2,4), areaIndex (0,2,9), areaIndex (0,4,9), (1023/1000)⟩ [79, 40] ⟨areaIndex (0,4,9),true,(225253/1000000)⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (1,2,5),true,(6707/20000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (0,2,5),true,(11693/40000)⟩⟩,
   .regular ⟨.polynomial 32,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[62],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[43, 22, 21, 78, 90, 72, 71],⟨areaIndex (1,3,8),true,(219653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[44, 23, 22, 79, 88, 14, 15],⟨areaIndex (1,7,8),true,(101383/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(101383/1000000)⟩, ⟨areaIndex (1,3,8),true,(219653/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(11693/40000)⟩, ⟨areaIndex (1,2,5),true,(6707/20000)⟩,
   ⟨areaIndex (0,4,9),true,(225253/1000000)⟩, ⟨areaIndex (2,5,8),true,(162553/500000)⟩, ⟨areaIndex (1,2,3),true,(6707/20000)⟩,
   ⟨areaIndex (0,4,5),true,(11693/40000)⟩, ⟨areaIndex (0,3,5),true,(328893/1000000)⟩, ⟨areaIndex (1,4,8),true,(18953/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[45, 24, 23, 80, 87, 69, 68],⟨areaIndex (2,3,8),true,(224051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[46, 25, 24, 81, 29, 58, 27],⟨areaIndex (3,8,9),true,(21799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[46, 32, 16, 79, 90, 86, 15],⟨areaIndex (0,7,8),true,(64797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[45, 63, 73, 80, 95, 90, 31],⟨areaIndex (0,3,7),true,(190101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[46, 64, 74, 81, 95, 90, 10],⟨areaIndex (0,4,7),true,(255917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[47, 65, 75, 82, 79, 74, 62],⟨areaIndex (3,4,7),true,(110187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[48, 66, 76, 83, 79, 74, 32],⟨areaIndex (3,5,7),true,(178541/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[49, 67, 77, 84, 8, 6, 5],⟨areaIndex (3,7,8),true,(18707/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[50, 68, 78, 85, 79, 73, 62],⟨areaIndex (4,5,7),true,(66371/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[51, 69, 79, 86, 20, 21, 61],⟨areaIndex (4,7,8),true,(21327/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[51, 66, 35, 11, 15, 13],⟨areaIndex (2,5,8),false,(73639/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 4, 74, 41, 104, 103, 101],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (2,5,8),false,(73639/125000)⟩, ⟨areaIndex (4,7,8),true,(21327/200000)⟩,
   ⟨areaIndex (4,5,7),true,(66371/200000)⟩, ⟨areaIndex (3,7,8),true,(18707/125000)⟩, ⟨areaIndex (3,5,7),true,(178541/500000)⟩,
   ⟨areaIndex (3,4,7),true,(110187/1000000)⟩, ⟨areaIndex (0,4,7),true,(255917/1000000)⟩, ⟨areaIndex (0,3,7),true,(190101/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(64797/500000)⟩, ⟨areaIndex (3,8,9),true,(21799/200000)⟩, ⟨areaIndex (2,3,8),true,(224051/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 68, 19, 11, 105, 104, 102],⟨areaIndex (0,1,8),true,(15131/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[16, 69, 20, 12, 17, 23],⟨areaIndex (0,5,8),true,(73931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[17, 70, 21, 13, 19, 87],⟨areaIndex (1,5,8),true,(259219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[18, 71, 22, 14, 84, 53],⟨areaIndex (2,4,8),false,(432743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[19, 72, 23, 15, 81, 75],⟨areaIndex (4,5,8),true,(52247/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[55, 8, 80, 46, 103, 21],⟨areaIndex (0,2,7),true,(102647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[56, 1, 25, 30, 84, 75, 44],⟨areaIndex (3,8,9),true,(13829/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[8, 36, 80, 82, 24, 95],⟨areaIndex (1,2,7),true,(12123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 37, 81, 83, 88, 19],⟨areaIndex (2,3,7),true,(144927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 38, 82, 84, 86, 33],⟨areaIndex (2,4,7),true,(135909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 39, 83, 85, 88, 48, 3],⟨areaIndex (3,7,9),true,(27621/250000)⟩⟩, .regular ⟨.polynomial 34,[84, 15],⟨areaIndex (2,3,5),true,(374753/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(374753/500000)⟩, ⟨areaIndex (3,7,9),true,(27621/250000)⟩, ⟨areaIndex (2,4,7),true,(135909/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(144927/1000000)⟩, ⟨areaIndex (1,2,7),true,(12123/125000)⟩, ⟨areaIndex (3,8,9),true,(13829/125000)⟩,
   ⟨areaIndex (0,2,7),true,(102647/1000000)⟩, ⟨areaIndex (4,5,8),true,(52247/500000)⟩, ⟨areaIndex (2,4,8),false,(432743/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(259219/1000000)⟩, ⟨areaIndex (0,5,8),true,(73931/500000)⟩, ⟨areaIndex (0,1,8),true,(15131/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[85, 14],⟨areaIndex (2,4,5),true,(141297/200000)⟩⟩, .regular ⟨.polynomial 36,[7, 21, 4],⟨areaIndex (0,2,3),true,(17507/40000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 23, 87],⟨areaIndex (0,2,8),true,(325241/1000000)⟩⟩, .regular ⟨.polynomial 38,[40, 13, 83],⟨areaIndex (0,3,5),true,(37333/100000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 42, 7],⟨areaIndex (1,2,3),true,(358717/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 29, 90],⟨areaIndex (1,2,8),true,(291367/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[86, 22, 47],⟨areaIndex (3,5,7),true,(190881/500000)⟩⟩, .regular ⟨.polynomial 42,[117, 94, 35, 9, 69],⟨areaIndex (0,2,7),true,(4363/40000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 93, 2, 95, 21],⟨areaIndex (1,2,7),true,(12367/125000)⟩⟩, .regular ⟨.polynomial 5,[9, 94, 32, 96, 22],⟨areaIndex (2,3,7),true,(15369/100000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 95, 46, 97, 23],⟨areaIndex (2,4,7),true,(3447/25000)⟩⟩, .regular ⟨.polynomial 7,[9, 92, 117, 101, 37],⟨areaIndex (0,3,9),true,(176711/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(176711/1000000)⟩, ⟨areaIndex (2,4,7),true,(3447/25000)⟩, ⟨areaIndex (2,3,7),true,(15369/100000)⟩,
   ⟨areaIndex (1,2,7),true,(12367/125000)⟩, ⟨areaIndex (0,2,7),true,(4363/40000)⟩, ⟨areaIndex (3,5,7),true,(190881/500000)⟩,
   ⟨areaIndex (1,2,8),true,(291367/1000000)⟩, ⟨areaIndex (1,2,3),true,(358717/1000000)⟩, ⟨areaIndex (0,3,5),true,(37333/100000)⟩,
   ⟨areaIndex (0,2,8),true,(325241/1000000)⟩, ⟨areaIndex (0,2,3),true,(17507/40000)⟩, ⟨areaIndex (2,4,5),true,(141297/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[7, 93, 110, 102, 38],⟨areaIndex (1,3,9),true,(39639/250000)⟩⟩, .regular ⟨.polynomial 9,[13, 94, 103, 96, 39],⟨areaIndex (3,5,9),true,(51211/200000)⟩⟩,
   .regular ⟨.polynomial 44,[124, 96, 118, 107, 22],⟨areaIndex (0,3,4),true,(155847/1000000)⟩⟩, .regular ⟨.polynomial 45,[43, 95, 11, 46, 42],⟨areaIndex (0,5,8),true,(16379/100000)⟩⟩,
   .regular ⟨.polynomial 46,[45, 9, 113, 103, 43],⟨areaIndex (1,5,7),true,(205467/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 97, 48, 100, 44],⟨areaIndex (4,5,8),true,(4231/40000)⟩⟩,
   .regular ⟨.polynomial 18,[105, 43, 103, 115, 49, 56, 86],⟨areaIndex (5,7,8),true,(10513/62500)⟩⟩, .regular ⟨.polynomial 21,[19, 113, 5, 10, 109, 2, 79],⟨areaIndex (1,3,7),true,(71613/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 51, 102, 48, 124, 20, 82],⟨areaIndex (0,3,8),true,(83689/500000)⟩⟩, .regular ⟨.polynomial 47,[40, 52, 35, 49, 125, 108, 83],⟨areaIndex (0,7,8),true,(69773/500000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 53, 38, 51, 47, 109, 49],⟨areaIndex (1,7,8),true,(129193/1000000)⟩⟩, .regular ⟨.polynomial 49,[24, 52, 117, 23, 10, 110, 83],⟨areaIndex (1,3,7),true,(30491/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(30491/200000)⟩, ⟨areaIndex (1,7,8),true,(129193/1000000)⟩, ⟨areaIndex (0,7,8),true,(69773/500000)⟩,
   ⟨areaIndex (0,3,8),true,(83689/500000)⟩, ⟨areaIndex (1,3,7),true,(71613/500000)⟩, ⟨areaIndex (5,7,8),true,(10513/62500)⟩,
   ⟨areaIndex (4,5,8),true,(4231/40000)⟩, ⟨areaIndex (1,5,7),true,(205467/1000000)⟩, ⟨areaIndex (0,5,8),true,(16379/100000)⟩,
   ⟨areaIndex (0,3,4),true,(155847/1000000)⟩, ⟨areaIndex (3,5,9),true,(51211/200000)⟩, ⟨areaIndex (1,3,9),true,(39639/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[134, 104, 128, 24, 21, 107, 94],⟨areaIndex (2,4,8),true,(44419/250000)⟩⟩, .regular ⟨.polynomial 24,[141, 7, 122, 129, 139, 107, 95],⟨areaIndex (1,4,8),true,(96687/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 120, 123, 110, 55, 27, 94],⟨areaIndex (5,7,9),true,(237881/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 47, 17],⟨areaIndex (0,2,3),true,(226433/500000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 6, 113],⟨areaIndex (0,2,8),true,(341621/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 13, 109],⟨areaIndex (0,3,5),true,(53021/125000)⟩⟩,
   .regular ⟨.polynomial 26,[134, 14, 12],⟨areaIndex (0,4,5),true,(72513/200000)⟩⟩, .regular ⟨.polynomial 27,[22, 7, 21],⟨areaIndex (1,2,3),true,(405081/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[23, 9, 117],⟨areaIndex (1,2,8),true,(321129/1000000)⟩⟩, .regular ⟨.polynomial 54,[24, 127, 117],⟨areaIndex (1,2,9),true,(35617/125000)⟩⟩,
   .regular ⟨.polynomial 28,[121, 119, 15],⟨areaIndex (2,5,8),true,(11069/31250)⟩⟩, .regular ⟨.polynomial 55,[122, 119, 8],⟨areaIndex (2,5,9),true,(423881/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(423881/1000000)⟩, ⟨areaIndex (2,5,8),true,(11069/31250)⟩, ⟨areaIndex (1,2,9),true,(35617/125000)⟩,
   ⟨areaIndex (1,2,8),true,(321129/1000000)⟩, ⟨areaIndex (1,2,3),true,(405081/1000000)⟩, ⟨areaIndex (0,4,5),true,(72513/200000)⟩,
   ⟨areaIndex (0,3,5),true,(53021/125000)⟩, ⟨areaIndex (0,2,8),true,(341621/1000000)⟩, ⟨areaIndex (0,2,3),true,(226433/500000)⟩,
   ⟨areaIndex (5,7,9),true,(237881/1000000)⟩, ⟨areaIndex (1,4,8),true,(96687/1000000)⟩, ⟨areaIndex (2,4,8),true,(44419/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 56,[18, 50, 17],⟨areaIndex (4,5,7),true,(190309/500000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (1,2,5),true,(405081/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (0,2,5),true,(72513/200000)⟩⟩, .regular ⟨.polynomial 33,[38],⟨areaIndex (2,3,4),false,(58703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[110, 120, 24, 19, 52, 16, 23],⟨areaIndex (1,7,8),true,(16307/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[110, 23, 25, 145, 157, 139, 138],⟨areaIndex (1,3,8),true,(109879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[111, 24, 26, 146, 14, 135, 42],⟨areaIndex (2,3,8),true,(29957/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[112, 25, 27, 147, 31, 124, 29],⟨areaIndex (3,8,9),true,(24791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[112, 34, 20, 35, 55, 15, 23],⟨areaIndex (0,7,8),true,(176107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[113, 35, 21, 36, 19, 20, 127],⟨areaIndex (4,7,8),true,(112417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[112, 130, 140, 37, 162, 18, 34],⟨areaIndex (0,3,7),true,(223029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[113, 131, 141, 38, 5, 4, 3],⟨areaIndex (3,7,8),true,(20257/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(20257/125000)⟩, ⟨areaIndex (0,3,7),true,(223029/1000000)⟩, ⟨areaIndex (4,7,8),true,(112417/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(176107/1000000)⟩, ⟨areaIndex (3,8,9),true,(24791/200000)⟩, ⟨areaIndex (2,3,8),true,(29957/125000)⟩,
   ⟨areaIndex (1,3,8),true,(109879/500000)⟩, ⟨areaIndex (1,7,8),true,(16307/125000)⟩, ⟨areaIndex (2,3,4),false,(58703/200000)⟩,
   ⟨areaIndex (0,2,5),true,(72513/200000)⟩, ⟨areaIndex (1,2,5),true,(405081/1000000)⟩, ⟨areaIndex (4,5,7),true,(190309/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[113, 128, 57, 6, 14, 138, 12],⟨areaIndex (2,8,9),true,(92231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[76, 129, 14, 6, 166, 165, 163],⟨areaIndex (0,1,8),true,(123559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[77, 130, 15, 7, 11, 20],⟨areaIndex (0,5,8),true,(25353/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[78, 131, 16, 8, 144, 113],⟨areaIndex (2,4,8),false,(400657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[79, 132, 17, 9, 79],⟨areaIndex (2,5,8),false,(71793/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[80, 133, 18, 10, 52, 136],⟨areaIndex (4,5,8),true,(108759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[116, 17, 141, 43, 164, 15],⟨areaIndex (0,2,7),true,(60357/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[117, 1, 20, 30, 145, 136, 41],⟨areaIndex (3,8,9),true,(62931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 37, 141, 143, 18, 23],⟨areaIndex (1,2,7),true,(11759/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 38, 142, 144, 57, 14],⟨areaIndex (2,3,7),true,(20021/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 39, 143, 145, 57, 33],⟨areaIndex (2,4,7),true,(71583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[6, 40, 144, 146, 23, 10],⟨areaIndex (2,7,9),true,(19701/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(19701/200000)⟩, ⟨areaIndex (2,4,7),true,(71583/500000)⟩, ⟨areaIndex (2,3,7),true,(20021/125000)⟩,
   ⟨areaIndex (1,2,7),true,(11759/100000)⟩, ⟨areaIndex (3,8,9),true,(62931/500000)⟩, ⟨areaIndex (0,2,7),true,(60357/500000)⟩,
   ⟨areaIndex (4,5,8),true,(108759/1000000)⟩, ⟨areaIndex (2,5,8),false,(71793/125000)⟩, ⟨areaIndex (2,4,8),false,(400657/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(25353/125000)⟩, ⟨areaIndex (0,1,8),true,(123559/1000000)⟩, ⟨areaIndex (2,8,9),true,(92231/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 41, 145, 147, 150, 46, 4],⟨areaIndex (3,7,9),true,(124723/1000000)⟩⟩, .regular ⟨.polynomial 34,[146, 13],⟨areaIndex (2,3,5),true,(380953/500000)⟩⟩,
   .regular ⟨.polynomial 35,[147, 16],⟨areaIndex (2,4,5),true,(712267/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 16, 5],⟨areaIndex (0,2,3),true,(503911/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 19, 149],⟨areaIndex (0,2,8),true,(389821/1000000)⟩⟩, .regular ⟨.polynomial 38,[44, 14, 145],⟨areaIndex (0,3,5),true,(231601/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 42, 8],⟨areaIndex (1,2,3),true,(430213/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 26, 152],⟨areaIndex (1,2,8),true,(170523/500000)⟩⟩,
   .regular ⟨.polynomial 57,[155, 8, 41],⟨areaIndex (2,5,9),true,(214693/500000)⟩⟩, .regular ⟨.polynomial 41,[149, 21, 50],⟨areaIndex (3,5,7),true,(13227/31250)⟩⟩,
   .regular ⟨.polynomial 58,[16, 24, 51],⟨areaIndex (4,5,7),true,(48673/125000)⟩⟩, .regular ⟨.polynomial 42,[181, 158, 32, 12, 133],⟨areaIndex (0,2,7),true,(15361/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(15361/125000)⟩, ⟨areaIndex (4,5,7),true,(48673/125000)⟩, ⟨areaIndex (3,5,7),true,(13227/31250)⟩,
   ⟨areaIndex (2,5,9),true,(214693/500000)⟩, ⟨areaIndex (1,2,8),true,(170523/500000)⟩, ⟨areaIndex (1,2,3),true,(430213/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(231601/500000)⟩, ⟨areaIndex (0,2,8),true,(389821/1000000)⟩, ⟨areaIndex (0,2,3),true,(503911/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(712267/1000000)⟩, ⟨areaIndex (2,3,5),true,(380953/500000)⟩, ⟨areaIndex (3,7,9),true,(124723/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[34, 157, 4, 159, 19],⟨areaIndex (1,2,7),true,(24163/200000)⟩⟩, .regular ⟨.polynomial 4,[166, 4, 163, 10, 100],⟨areaIndex (2,4,9),true,(25819/200000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 159, 31, 161, 21],⟨areaIndex (2,3,7),true,(2534/15625)⟩⟩, .regular ⟨.polynomial 6,[12, 160, 50, 162, 22],⟨areaIndex (2,4,7),true,(144103/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[163, 27, 7, 161, 23],⟨areaIndex (2,7,9),true,(24849/250000)⟩⟩, .regular ⟨.polynomial 7,[13, 158, 62, 167, 37],⟨areaIndex (0,3,9),true,(209043/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 159, 176, 168, 38],⟨areaIndex (1,3,9),true,(93977/500000)⟩⟩, .regular ⟨.polynomial 9,[17, 160, 169, 162, 39],⟨areaIndex (3,5,9),true,(67719/250000)⟩⟩,
   .regular ⟨.polynomial 44,[190, 162, 184, 173, 28],⟨areaIndex (0,3,4),true,(21041/125000)⟩⟩, .regular ⟨.polynomial 45,[42, 161, 15, 46, 108],⟨areaIndex (0,5,8),true,(54517/250000)⟩⟩,
   .regular ⟨.polynomial 46,[44, 12, 179, 169, 109],⟨areaIndex (1,5,7),true,(31669/125000)⟩⟩, .regular ⟨.polynomial 11,[20, 163, 48, 166, 110],⟨areaIndex (4,5,8),true,(109351/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(109351/1000000)⟩, ⟨areaIndex (1,5,7),true,(31669/125000)⟩, ⟨areaIndex (0,5,8),true,(54517/250000)⟩,
   ⟨areaIndex (0,3,4),true,(21041/125000)⟩, ⟨areaIndex (3,5,9),true,(67719/250000)⟩, ⟨areaIndex (1,3,9),true,(93977/500000)⟩,
   ⟨areaIndex (0,3,9),true,(209043/1000000)⟩, ⟨areaIndex (2,7,9),true,(24849/250000)⟩, ⟨areaIndex (2,4,7),true,(144103/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2534/15625)⟩, ⟨areaIndex (2,4,9),true,(25819/200000)⟩, ⟨areaIndex (1,2,7),true,(24163/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[171, 42, 169, 181, 49, 60, 152],⟨areaIndex (5,7,8),true,(38263/200000)⟩⟩, .regular ⟨.polynomial 21,[23, 179, 5, 12, 175, 2, 145],⟨areaIndex (1,3,7),true,(159537/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 51, 168, 47, 190, 24, 148],⟨areaIndex (0,3,8),true,(37251/200000)⟩⟩, .regular ⟨.polynomial 48,[1, 52, 39, 49, 45, 174, 114],⟨areaIndex (1,7,8),true,(157213/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[27, 50, 182, 26, 9, 175, 148],⟨areaIndex (1,3,7),true,(43559/250000)⟩⟩, .regular ⟨.polynomial 23,[199, 169, 193, 27, 24, 172, 159],⟨areaIndex (2,4,8),true,(185811/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 14, 21, 108, 180, 19, 117],⟨areaIndex (4,7,9),true,(67563/500000)⟩⟩, .regular ⟨.polynomial 24,[207, 7, 188, 195, 205, 173, 161],⟨areaIndex (1,4,8),true,(48691/500000)⟩⟩,
   .regular ⟨.polynomial 61,[209, 1, 202, 186, 207, 15, 159],⟨areaIndex (0,7,9),true,(110159/1000000)⟩⟩, .regular ⟨.polynomial 50,[31, 187, 190, 16, 55, 32, 161],⟨areaIndex (5,7,9),true,(52947/200000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 47, 19],⟨areaIndex (0,2,3),true,(508093/1000000)⟩⟩, .regular ⟨.polynomial 52,[23, 50, 180],⟨areaIndex (0,2,8),true,(78399/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(78399/200000)⟩, ⟨areaIndex (0,2,3),true,(508093/1000000)⟩, ⟨areaIndex (5,7,9),true,(52947/200000)⟩,
   ⟨areaIndex (0,7,9),true,(110159/1000000)⟩, ⟨areaIndex (1,4,8),true,(48691/500000)⟩, ⟨areaIndex (4,7,9),true,(67563/500000)⟩,
   ⟨areaIndex (2,4,8),true,(185811/1000000)⟩, ⟨areaIndex (1,3,7),true,(43559/250000)⟩, ⟨areaIndex (1,7,8),true,(157213/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(37251/200000)⟩, ⟨areaIndex (1,3,7),true,(159537/1000000)⟩, ⟨areaIndex (5,7,8),true,(38263/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 62,[24, 3, 19],⟨areaIndex (0,2,9),true,(332443/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 15, 177],⟨areaIndex (0,3,5),true,(497323/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[202, 16, 14],⟨areaIndex (0,4,5),true,(420419/1000000)⟩⟩, .regular ⟨.polynomial 27,[26, 10, 24],⟨areaIndex (1,2,3),true,(457227/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[27, 12, 185],⟨areaIndex (1,2,8),true,(92757/250000)⟩⟩, .regular ⟨.polynomial 28,[188, 186, 16],⟨areaIndex (2,5,8),true,(75463/200000)⟩⟩,
   .regular ⟨.polynomial 55,[189, 25, 8],⟨areaIndex (2,5,9),true,(457131/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (1,2,5),true,(457227/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (0,2,5),true,(420419/1000000)⟩⟩, .regular ⟨.polynomial 33,[42],⟨areaIndex (2,3,4),false,(287733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[175, 22, 24, 210, 222, 204, 203],⟨areaIndex (1,3,8),true,(54949/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[176, 23, 25, 211, 12, 200, 45],⟨areaIndex (2,3,8),true,(250467/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(250467/1000000)⟩, ⟨areaIndex (1,3,8),true,(54949/250000)⟩, ⟨areaIndex (2,3,4),false,(287733/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(420419/1000000)⟩, ⟨areaIndex (1,2,5),true,(457227/1000000)⟩, ⟨areaIndex (2,5,9),true,(457131/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(75463/200000)⟩, ⟨areaIndex (1,2,8),true,(92757/250000)⟩, ⟨areaIndex (1,2,3),true,(457227/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(420419/1000000)⟩, ⟨areaIndex (0,3,5),true,(497323/1000000)⟩, ⟨areaIndex (0,2,9),true,(332443/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[177, 24, 26, 212, 11, 34, 5],⟨areaIndex (2,8,9),true,(197071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[178, 25, 27, 213, 31, 190, 29],⟨areaIndex (3,8,9),true,(65337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[178, 35, 21, 37, 60, 14, 23],⟨areaIndex (0,7,8),true,(201867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[179, 36, 22, 38, 19, 21, 193],⟨areaIndex (4,7,8),true,(4693/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[178, 35, 206, 39, 228, 17, 34],⟨areaIndex (0,3,7),true,(30097/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[179, 36, 207, 40, 211, 206, 194],⟨areaIndex (3,4,7),true,(55527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[180, 37, 208, 41, 7, 6, 4],⟨areaIndex (3,7,8),true,(169413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[142, 195, 13, 7, 232, 231, 229],⟨areaIndex (0,1,8),true,(7847/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[143, 196, 14, 8, 11, 18],⟨areaIndex (0,5,8),true,(62499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[144, 197, 15, 9, 144],⟨areaIndex (2,3,8),false,(87337/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[145, 198, 16, 10, 211, 180],⟨areaIndex (2,4,8),false,(375181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[146, 199, 17, 11, 146],⟨areaIndex (2,5,8),false,(563533/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(563533/1000000)⟩, ⟨areaIndex (2,4,8),false,(375181/1000000)⟩, ⟨areaIndex (2,3,8),false,(87337/200000)⟩,
   ⟨areaIndex (0,5,8),true,(62499/250000)⟩, ⟨areaIndex (0,1,8),true,(7847/62500)⟩, ⟨areaIndex (3,7,8),true,(169413/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(55527/500000)⟩, ⟨areaIndex (0,3,7),true,(30097/125000)⟩, ⟨areaIndex (4,7,8),true,(4693/40000)⟩,
   ⟨areaIndex (0,7,8),true,(201867/1000000)⟩, ⟨areaIndex (3,8,9),true,(65337/500000)⟩, ⟨areaIndex (2,8,9),true,(197071/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 35, 205, 207, 15, 24],⟨areaIndex (0,2,7),true,(16759/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 36, 206, 208, 17, 20],⟨areaIndex (1,2,7),true,(136687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 37, 207, 209, 60, 14],⟨areaIndex (2,3,7),true,(5221/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[3, 38, 208, 210, 20, 14],⟨areaIndex (2,7,9),true,(107963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 39, 209, 211, 214, 44, 14],⟨areaIndex (3,7,9),true,(32143/250000)⟩⟩, .regular ⟨.polynomial 34,[210, 10],⟨areaIndex (2,3,5),true,(769263/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[211, 14],⟨areaIndex (2,4,5),true,(28687/40000)⟩⟩, .regular ⟨.polynomial 36,[6, 14, 4],⟨areaIndex (0,2,3),true,(3387/6250)⟩⟩,
   .regular ⟨.polynomial 37,[7, 17, 213],⟨areaIndex (0,2,8),true,(428939/1000000)⟩⟩, .regular ⟨.polynomial 38,[42, 12, 209],⟨areaIndex (0,3,5),true,(529251/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 41, 7],⟨areaIndex (1,2,3),true,(95599/200000)⟩⟩, .regular ⟨.polynomial 40,[9, 43, 216],⟨areaIndex (1,2,8),true,(3869/10000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(3869/10000)⟩, ⟨areaIndex (1,2,3),true,(95599/200000)⟩, ⟨areaIndex (0,3,5),true,(529251/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(428939/1000000)⟩, ⟨areaIndex (0,2,3),true,(3387/6250)⟩, ⟨areaIndex (2,4,5),true,(28687/40000)⟩,
   ⟨areaIndex (2,3,5),true,(769263/1000000)⟩, ⟨areaIndex (3,7,9),true,(32143/250000)⟩, ⟨areaIndex (2,7,9),true,(107963/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(5221/31250)⟩, ⟨areaIndex (1,2,7),true,(136687/1000000)⟩, ⟨areaIndex (0,2,7),true,(16759/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 57,[219, 8, 38],⟨areaIndex (2,5,9),true,(232849/500000)⟩⟩, .regular ⟨.polynomial 63,[28, 218, 4, 220, 13],⟨areaIndex (0,2,7),true,(140169/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[30, 219, 2, 221, 14],⟨areaIndex (1,2,7),true,(69653/500000)⟩⟩, .regular ⟨.polynomial 5,[9, 220, 27, 222, 15],⟨areaIndex (2,3,7),true,(84143/500000)⟩⟩,
   .regular ⟨.polynomial 59,[223, 27, 3, 221, 16],⟨areaIndex (2,7,9),true,(1709/15625)⟩⟩, .regular ⟨.polynomial 7,[9, 218, 56, 227, 31],⟨areaIndex (0,3,9),true,(229563/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 219, 236, 228, 32],⟨areaIndex (1,3,9),true,(8287/40000)⟩⟩, .regular ⟨.polynomial 9,[13, 220, 229, 222, 33],⟨areaIndex (3,5,9),true,(278697/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[250, 222, 244, 233, 21],⟨areaIndex (0,3,4),true,(89879/500000)⟩⟩, .regular ⟨.polynomial 45,[36, 221, 11, 39, 168],⟨areaIndex (0,5,8),true,(131639/500000)⟩⟩,
   .regular ⟨.polynomial 64,[52, 222, 40, 224, 24],⟨areaIndex (4,5,8),true,(119927/1000000)⟩⟩, .regular ⟨.polynomial 18,[230, 36, 228, 240, 41, 54, 211],⟨areaIndex (5,7,8),true,(104119/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(104119/500000)⟩, ⟨areaIndex (4,5,8),true,(119927/1000000)⟩, ⟨areaIndex (0,5,8),true,(131639/500000)⟩,
   ⟨areaIndex (0,3,4),true,(89879/500000)⟩, ⟨areaIndex (3,5,9),true,(278697/1000000)⟩, ⟨areaIndex (1,3,9),true,(8287/40000)⟩,
   ⟨areaIndex (0,3,9),true,(229563/1000000)⟩, ⟨areaIndex (2,7,9),true,(1709/15625)⟩, ⟨areaIndex (2,3,7),true,(84143/500000)⟩,
   ⟨areaIndex (1,2,7),true,(69653/500000)⟩, ⟨areaIndex (0,2,7),true,(140169/1000000)⟩, ⟨areaIndex (2,5,9),true,(232849/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[3, 42, 226, 39, 248, 18, 206],⟨areaIndex (0,3,8),true,(202439/1000000)⟩⟩, .regular ⟨.polynomial 65,[243, 232, 31, 41, 56, 18, 172],⟨areaIndex (1,4,7),true,(42093/200000)⟩⟩,
   .regular ⟨.polynomial 48,[57, 44, 31, 42, 39, 233, 173],⟨areaIndex (1,7,8),true,(90211/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 43, 241, 21, 8, 234, 207],⟨areaIndex (1,3,7),true,(187707/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[20, 5, 22, 252, 43, 230, 218],⟨areaIndex (2,4,8),true,(199549/1000000)⟩⟩, .regular ⟨.polynomial 67,[266, 24, 21, 243, 265, 12, 217],⟨areaIndex (0,7,9),true,(116839/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[24, 244, 247, 13, 46, 25, 218],⟨areaIndex (5,7,9),true,(286649/1000000)⟩⟩, .regular ⟨.polynomial 51,[17, 38, 15],⟨areaIndex (0,2,3),true,(549231/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 41, 237],⟨areaIndex (0,2,8),true,(108759/250000)⟩⟩, .regular ⟨.polynomial 62,[19, 3, 16],⟨areaIndex (0,2,9),true,(22899/62500)⟩⟩,
   .regular ⟨.polynomial 25,[9, 12, 234],⟨areaIndex (0,3,5),true,(558717/1000000)⟩⟩, .regular ⟨.polynomial 26,[259, 13, 12],⟨areaIndex (0,4,5),true,(95241/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(95241/200000)⟩, ⟨areaIndex (0,3,5),true,(558717/1000000)⟩, ⟨areaIndex (0,2,9),true,(22899/62500)⟩,
   ⟨areaIndex (0,2,8),true,(108759/250000)⟩, ⟨areaIndex (0,2,3),true,(549231/1000000)⟩, ⟨areaIndex (5,7,9),true,(286649/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(116839/1000000)⟩, ⟨areaIndex (2,4,8),true,(199549/1000000)⟩, ⟨areaIndex (1,3,7),true,(187707/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(90211/500000)⟩, ⟨areaIndex (1,4,7),true,(42093/200000)⟩, ⟨areaIndex (0,3,8),true,(202439/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[21, 8, 20],⟨areaIndex (1,2,3),true,(495299/1000000)⟩⟩, .regular ⟨.polynomial 53,[22, 10, 242],⟨areaIndex (1,2,8),true,(51591/125000)⟩⟩,
   .regular ⟨.polynomial 28,[245, 243, 14],⟨areaIndex (2,5,8),true,(197119/500000)⟩⟩, .regular ⟨.polynomial 55,[246, 22, 8],⟨areaIndex (2,5,9),true,(19561/40000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (1,2,5),true,(495299/1000000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (0,2,5),true,(95241/200000)⟩⟩,
   .regular ⟨.polynomial 33,[35],⟨areaIndex (2,3,4),false,(11313/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[233, 243, 21, 18, 9, 253, 3],⟨areaIndex (2,8,9),true,(13311/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[233, 21, 22, 268, 280, 262, 261],⟨areaIndex (1,3,8),true,(219909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[234, 22, 23, 269, 13, 258, 39],⟨areaIndex (2,3,8),true,(263019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[235, 23, 24, 270, 28, 247, 26],⟨areaIndex (3,8,9),true,(27273/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[235, 31, 19, 32, 51, 14, 22],⟨areaIndex (0,7,8),true,(224691/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(224691/1000000)⟩, ⟨areaIndex (3,8,9),true,(27273/200000)⟩, ⟨areaIndex (2,3,8),true,(263019/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(219909/1000000)⟩, ⟨areaIndex (2,8,9),true,(13311/62500)⟩, ⟨areaIndex (2,3,4),false,(11313/40000)⟩,
   ⟨areaIndex (0,2,5),true,(95241/200000)⟩, ⟨areaIndex (1,2,5),true,(495299/1000000)⟩, ⟨areaIndex (2,5,9),true,(19561/40000)⟩,
   ⟨areaIndex (2,5,8),true,(197119/500000)⟩, ⟨areaIndex (1,2,8),true,(51591/125000)⟩, ⟨areaIndex (1,2,3),true,(495299/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[234, 31, 262, 33, 284, 16, 30],⟨areaIndex (0,3,7),true,(255077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[235, 32, 263, 34, 4, 3, 2],⟨areaIndex (3,7,8),true,(176881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[197, 250, 11, 4, 287, 286, 284],⟨areaIndex (0,1,8),true,(127013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[198, 251, 12, 5, 9, 16],⟨areaIndex (0,5,8),true,(1823/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[199, 252, 13, 6, 11, 269],⟨areaIndex (1,5,8),true,(323429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[200, 253, 14, 7, 200],⟨areaIndex (2,3,8),false,(209881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[201, 254, 15, 8, 267, 236],⟨areaIndex (2,4,8),false,(356523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[202, 255, 16, 9, 202],⟨areaIndex (2,5,8),false,(550981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 32, 261, 263, 14, 23],⟨areaIndex (0,2,7),true,(9613/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 33, 262, 264, 16, 19],⟨areaIndex (1,2,7),true,(30653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,3, false⟩,[2, 34, 263, 265, 246, 275, 13],⟨areaIndex (1,3,7),false,(39591/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 35, 264, 266, 53, 13],⟨areaIndex (2,3,7),true,(87119/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(87119/500000)⟩, ⟨areaIndex (1,3,7),false,(39591/125000)⟩, ⟨areaIndex (1,2,7),true,(30653/200000)⟩,
   ⟨areaIndex (0,2,7),true,(9613/62500)⟩, ⟨areaIndex (2,5,8),false,(550981/1000000)⟩, ⟨areaIndex (2,4,8),false,(356523/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(209881/500000)⟩, ⟨areaIndex (1,5,8),true,(323429/1000000)⟩, ⟨areaIndex (0,5,8),true,(1823/6250)⟩,
   ⟨areaIndex (0,1,8),true,(127013/1000000)⟩, ⟨areaIndex (3,7,8),true,(176881/1000000)⟩, ⟨areaIndex (0,3,7),true,(255077/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[4, 36, 265, 267, 20, 16],⟨areaIndex (2,7,9),true,(11849/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 37, 266, 268, 271, 41, 14],⟨areaIndex (3,7,9),true,(131663/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[267, 12],⟨areaIndex (2,3,5),true,(776731/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 14, 3],⟨areaIndex (0,2,3),true,(583123/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 16, 269],⟨areaIndex (0,2,8),true,(471499/1000000)⟩⟩, .regular ⟨.polynomial 38,[40, 13, 265],⟨areaIndex (0,3,5),true,(587119/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 38, 6],⟨areaIndex (1,2,3),true,(51521/100000)⟩⟩, .regular ⟨.polynomial 40,[9, 40, 272],⟨areaIndex (1,2,8),true,(426687/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[23, 15, 268],⟨areaIndex (1,3,5),true,(318169/500000)⟩⟩, .regular ⟨.polynomial 57,[276, 8, 38],⟨areaIndex (2,5,9),true,(498139/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[28, 275, 5, 277, 14],⟨areaIndex (0,2,7),true,(79981/500000)⟩⟩, .regular ⟨.polynomial 43,[30, 276, 3, 278, 15],⟨areaIndex (1,2,7),true,(155621/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(155621/1000000)⟩, ⟨areaIndex (0,2,7),true,(79981/500000)⟩, ⟨areaIndex (2,5,9),true,(498139/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(318169/500000)⟩, ⟨areaIndex (1,2,8),true,(426687/1000000)⟩, ⟨areaIndex (1,2,3),true,(51521/100000)⟩,
   ⟨areaIndex (0,3,5),true,(587119/1000000)⟩, ⟨areaIndex (0,2,8),true,(471499/1000000)⟩, ⟨areaIndex (0,2,3),true,(583123/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(776731/1000000)⟩, ⟨areaIndex (3,7,9),true,(131663/1000000)⟩, ⟨areaIndex (2,7,9),true,(11849/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 5,[9, 277, 26, 279, 16],⟨areaIndex (2,3,7),true,(175499/1000000)⟩⟩, .regular ⟨.polynomial 59,[280, 29, 3, 278, 17],⟨areaIndex (2,7,9),true,(30007/250000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 276, 49, 287, 20],⟨areaIndex (0,3,4),true,(37261/200000)⟩⟩, .regular ⟨.polynomial 7,[11, 276, 0, 285, 32],⟨areaIndex (0,3,9),true,(253007/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[9, 278, 31, 289, 22],⟨areaIndex (1,3,4),true,(176187/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 278, 0, 287, 34],⟨areaIndex (1,3,9),true,(56837/250000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 279, 288, 281, 35],⟨areaIndex (3,5,9),true,(285989/1000000)⟩⟩, .regular ⟨.polynomial 44,[309, 281, 303, 292, 24],⟨areaIndex (0,3,4),true,(37833/200000)⟩⟩,
   .regular ⟨.polynomial 45,[38, 280, 14, 41, 227],⟨areaIndex (0,5,8),true,(152013/500000)⟩⟩, .regular ⟨.polynomial 10,[40, 281, 12, 42, 228],⟨areaIndex (1,5,8),true,(327377/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[53, 282, 43, 284, 28],⟨areaIndex (4,5,8),true,(26311/200000)⟩⟩, .regular ⟨.polynomial 18,[290, 38, 288, 14, 44, 55, 271],⟨areaIndex (5,7,8),true,(55343/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(55343/250000)⟩, ⟨areaIndex (4,5,8),true,(26311/200000)⟩, ⟨areaIndex (1,5,8),true,(327377/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(152013/500000)⟩, ⟨areaIndex (0,3,4),true,(37833/200000)⟩, ⟨areaIndex (3,5,9),true,(285989/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(56837/250000)⟩, ⟨areaIndex (1,3,4),true,(176187/1000000)⟩, ⟨areaIndex (0,3,9),true,(253007/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(37261/200000)⟩, ⟨areaIndex (2,7,9),true,(30007/250000)⟩, ⟨areaIndex (2,3,7),true,(175499/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 71,[297, 298, 285, 12, 294, 58, 25],⟨areaIndex (2,4,9),true,(28453/200000)⟩⟩, .regular ⟨.polynomial 22,[5, 46, 287, 43, 309, 22, 267],⟨areaIndex (0,3,8),true,(216769/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[37, 47, 36, 44, 0, 293, 233],⟨areaIndex (0,7,8),true,(225967/1000000)⟩⟩, .regular ⟨.polynomial 48,[59, 48, 37, 46, 42, 294, 234],⟨areaIndex (1,7,8),true,(200729/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[26, 47, 302, 25, 10, 295, 268],⟨areaIndex (1,3,7),true,(49749/250000)⟩⟩, .regular ⟨.polynomial 49,[27, 48, 303, 26, 11, 296, 30],⟨areaIndex (2,5,9),true,(500719/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[31, 270, 304, 27, 12, 297, 49],⟨areaIndex (3,7,9),false,(3211/10000)⟩⟩, .regular ⟨.polynomial 24,[327, 8, 22, 315, 325, 293, 281],⟨areaIndex (1,4,8),true,(51331/500000)⟩⟩,
   .regular ⟨.polynomial 66,[28, 9, 29, 316, 50, 294, 282],⟨areaIndex (2,4,8),true,(219551/1000000)⟩⟩, .regular ⟨.polynomial 73,[14, 0, 3, 295, 303, 10, 240],⟨areaIndex (4,8,9),true,(67029/500000)⟩⟩,
   .regular ⟨.polynomial 74,[30, 0, 8, 9, 29, 295, 40],⟨areaIndex (0,4,9),true,(364159/1000000)⟩⟩, .regular ⟨.polynomial 67,[332, 33, 31, 309, 331, 21, 283],⟨areaIndex (0,7,9),true,(125403/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(125403/1000000)⟩, ⟨areaIndex (0,4,9),true,(364159/1000000)⟩, ⟨areaIndex (4,8,9),true,(67029/500000)⟩,
   ⟨areaIndex (2,4,8),true,(219551/1000000)⟩, ⟨areaIndex (1,4,8),true,(51331/500000)⟩, ⟨areaIndex (3,7,9),false,(3211/10000)⟩,
   ⟨areaIndex (2,5,9),true,(500719/1000000)⟩, ⟨areaIndex (1,3,7),true,(49749/250000)⟩, ⟨areaIndex (1,7,8),true,(200729/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(225967/1000000)⟩, ⟨areaIndex (0,3,8),true,(216769/1000000)⟩, ⟨areaIndex (2,4,9),true,(28453/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 50,[33, 310, 27, 22, 55, 34, 284],⟨areaIndex (5,7,9),true,(308107/1000000)⟩⟩, .regular ⟨.polynomial 51,[26, 48, 24],⟨areaIndex (0,2,3),true,(295269/500000)⟩⟩,
   .regular ⟨.polynomial 52,[27, 11, 303],⟨areaIndex (0,2,8),true,(478929/1000000)⟩⟩, .regular ⟨.polynomial 62,[28, 3, 25],⟨areaIndex (0,2,9),true,(405393/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 19, 300],⟨areaIndex (0,3,5),true,(122759/200000)⟩⟩, .regular ⟨.polynomial 26,[325, 20, 18],⟨areaIndex (0,4,5),true,(528581/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[30, 13, 29],⟨areaIndex (1,2,3),true,(132529/250000)⟩⟩, .regular ⟨.polynomial 53,[31, 15, 308],⟨areaIndex (1,2,8),true,(8987/20000)⟩⟩,
   .regular ⟨.polynomial 75,[59, 22, 304],⟨areaIndex (1,3,5),true,(320143/500000)⟩⟩, .regular ⟨.polynomial 76,[12, 66, 22],⟨areaIndex (2,4,5),true,(11646/15625)⟩⟩,
   .regular ⟨.polynomial 76,[288, 13, 23],⟨areaIndex (2,5,8),false,(530471/1000000)⟩⟩, .regular ⟨.polynomial 28,[314, 312, 23],⟨areaIndex (2,5,8),true,(101843/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(101843/250000)⟩, ⟨areaIndex (2,5,8),false,(530471/1000000)⟩, ⟨areaIndex (2,4,5),true,(11646/15625)⟩,
   ⟨areaIndex (1,3,5),true,(320143/500000)⟩, ⟨areaIndex (1,2,8),true,(8987/20000)⟩, ⟨areaIndex (1,2,3),true,(132529/250000)⟩,
   ⟨areaIndex (0,4,5),true,(528581/1000000)⟩, ⟨areaIndex (0,3,5),true,(122759/200000)⟩, ⟨areaIndex (0,2,9),true,(405393/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(478929/1000000)⟩, ⟨areaIndex (0,2,3),true,(295269/500000)⟩, ⟨areaIndex (5,7,9),true,(308107/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 55,[315, 34, 11],⟨areaIndex (2,5,9),true,(104227/200000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(132529/250000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (0,2,5),true,(528581/1000000)⟩⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (2,3,4),false,(3979/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[301, 29, 31, 336, 348, 35, 7],⟨areaIndex (1,3,8),true,(229403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[302, 30, 32, 337, 15, 326, 50],⟨areaIndex (2,3,8),true,(138687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[303, 31, 33, 338, 14, 29, 5],⟨areaIndex (2,8,9),true,(232289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[304, 32, 34, 339, 39, 316, 36],⟨areaIndex (3,8,9),true,(7163/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[304, 43, 27, 44, 65, 17, 30],⟨areaIndex (0,7,8),true,(248047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[303, 43, 331, 45, 353, 19, 41],⟨areaIndex (0,3,7),true,(271429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[304, 44, 332, 46, 353, 348, 23],⟨areaIndex (0,4,7),true,(305007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[305, 45, 333, 47, 6, 5, 3],⟨areaIndex (3,7,8),true,(23431/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23431/125000)⟩, ⟨areaIndex (0,4,7),true,(305007/1000000)⟩, ⟨areaIndex (0,3,7),true,(271429/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(248047/1000000)⟩, ⟨areaIndex (3,8,9),true,(7163/50000)⟩, ⟨areaIndex (2,8,9),true,(232289/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(138687/500000)⟩, ⟨areaIndex (1,3,8),true,(229403/1000000)⟩, ⟨areaIndex (2,3,4),false,(3979/15625)⟩,
   ⟨areaIndex (0,2,5),true,(528581/1000000)⟩, ⟨areaIndex (1,2,5),true,(132529/250000)⟩, ⟨areaIndex (2,5,9),true,(104227/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[267, 320, 12, 6, 22, 310],⟨areaIndex (0,3,8),false,(167017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[268, 321, 13, 7, 10, 20],⟨areaIndex (0,5,8),true,(329879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[269, 322, 14, 8, 12, 17],⟨areaIndex (1,5,8),true,(68387/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[270, 323, 15, 9, 270],⟨areaIndex (2,3,8),false,(101657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[271, 324, 16, 10, 337, 306],⟨areaIndex (2,4,8),false,(171021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[18, 41, 330, 332, 14, 26],⟨areaIndex (0,2,7),true,(22079/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[19, 42, 331, 333, 320, 25, 40],⟨areaIndex (0,3,7),false,(205201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[20, 43, 332, 334, 17, 23],⟨areaIndex (1,2,7),true,(34343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,3, false⟩,[21, 44, 333, 335, 316, 23, 15],⟨areaIndex (1,3,7),false,(18637/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[22, 45, 334, 336, 66, 15],⟨areaIndex (2,3,7),true,(184801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[23, 46, 335, 337, 24, 37],⟨areaIndex (2,4,7),true,(169161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[24, 47, 336, 338, 22, 16],⟨areaIndex (2,7,9),true,(132087/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(132087/1000000)⟩, ⟨areaIndex (2,4,7),true,(169161/1000000)⟩, ⟨areaIndex (2,3,7),true,(184801/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(18637/62500)⟩, ⟨areaIndex (1,2,7),true,(34343/200000)⟩, ⟨areaIndex (0,3,7),false,(205201/500000)⟩,
   ⟨areaIndex (0,2,7),true,(22079/125000)⟩, ⟨areaIndex (2,4,8),false,(171021/500000)⟩, ⟨areaIndex (2,3,8),false,(101657/250000)⟩,
   ⟨areaIndex (1,5,8),true,(68387/200000)⟩, ⟨areaIndex (0,5,8),true,(329879/1000000)⟩, ⟨areaIndex (0,3,8),false,(167017/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[25, 48, 337, 339, 342, 53, 16],⟨areaIndex (3,7,9),true,(27129/200000)⟩⟩, .support 77 ⟨areaIndex (0,3,9), areaIndex (3,7,9), areaIndex (0,3,7), (1042441/1000000)⟩ [6, 42] ⟨areaIndex (0,3,9),false,(59309/100000)⟩,
   .regular ⟨.polynomial 34,[339, 14],⟨areaIndex (2,3,5),true,(393649/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 17, 5],⟨areaIndex (0,2,3),true,(316431/500000)⟩⟩,
   .regular ⟨.polynomial 78,[10, 17, 5],⟨areaIndex (0,2,4),true,(1627/2500)⟩⟩, .regular ⟨.polynomial 37,[11, 20, 342],⟨areaIndex (0,2,8),true,(517679/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[52, 16, 338],⟨areaIndex (0,3,5),true,(19989/31250)⟩⟩, .regular ⟨.polynomial 39,[11, 50, 9],⟨areaIndex (1,2,3),true,(69439/125000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 52, 345],⟨areaIndex (1,2,8),true,(116361/250000)⟩⟩, .regular ⟨.polynomial 79,[13, 355, 9],⟨areaIndex (1,2,9),true,(198401/500000)⟩⟩,
   .regular ⟨.polynomial 68,[29, 19, 342],⟨areaIndex (1,3,5),true,(332169/500000)⟩⟩, .regular ⟨.polynomial 57,[350, 11, 46],⟨areaIndex (2,5,9),true,(266597/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(266597/500000)⟩, ⟨areaIndex (1,3,5),true,(332169/500000)⟩, ⟨areaIndex (1,2,9),true,(198401/500000)⟩,
   ⟨areaIndex (1,2,8),true,(116361/250000)⟩, ⟨areaIndex (1,2,3),true,(69439/125000)⟩, ⟨areaIndex (0,3,5),true,(19989/31250)⟩,
   ⟨areaIndex (0,2,8),true,(517679/1000000)⟩, ⟨areaIndex (0,2,4),true,(1627/2500)⟩, ⟨areaIndex (0,2,3),true,(316431/500000)⟩,
   ⟨areaIndex (2,3,5),true,(393649/500000)⟩, ⟨areaIndex (0,3,9),false,(59309/100000)⟩, ⟨areaIndex (3,7,9),true,(27129/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 41,[344, 24, 60],⟨areaIndex (3,5,7),true,(25091/50000)⟩⟩, .regular ⟨.polynomial 63,[34, 350, 7, 352, 38],⟨areaIndex (0,2,7),true,(91713/500000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 351, 5, 353, 39],⟨areaIndex (1,2,7),true,(174537/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 352, 33, 354, 40],⟨areaIndex (2,3,7),true,(186653/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 350, 62, 361, 24],⟨areaIndex (0,3,4),true,(3248/15625)⟩⟩, .regular ⟨.polynomial 7,[13, 350, 0, 359, 37],⟨areaIndex (0,3,9),true,(153517/500000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 351, 1, 360, 16],⟨areaIndex (2,3,4),true,(16479/125000)⟩⟩, .regular ⟨.polynomial 70,[11, 353, 38, 0, 27],⟨areaIndex (1,3,4),true,(8057/40000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 353, 0, 362, 40],⟨areaIndex (1,3,9),true,(17277/62500)⟩⟩, .regular ⟨.polynomial 9,[18, 354, 363, 356, 41],⟨areaIndex (3,5,9),true,(321483/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 356, 378, 3, 29],⟨areaIndex (0,3,4),true,(106397/500000)⟩⟩, .regular ⟨.polynomial 45,[44, 355, 16, 47, 302],⟨areaIndex (0,5,8),true,(341491/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(341491/1000000)⟩, ⟨areaIndex (0,3,4),true,(106397/500000)⟩, ⟨areaIndex (3,5,9),true,(321483/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(17277/62500)⟩, ⟨areaIndex (1,3,4),true,(8057/40000)⟩, ⟨areaIndex (2,3,4),true,(16479/125000)⟩,
   ⟨areaIndex (0,3,9),true,(153517/500000)⟩, ⟨areaIndex (0,3,4),true,(3248/15625)⟩, ⟨areaIndex (2,3,7),true,(186653/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(174537/1000000)⟩, ⟨areaIndex (0,2,7),true,(91713/500000)⟩, ⟨areaIndex (3,5,7),true,(25091/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 46,[46, 11, 13, 363, 303],⟨areaIndex (1,5,7),true,(180709/500000)⟩⟩, .regular ⟨.polynomial 10,[47, 357, 14, 49, 304],⟨areaIndex (1,5,8),true,(176369/500000)⟩⟩,
   .regular ⟨.polynomial 80,[11, 25, 372, 10, 29],⟨areaIndex (2,7,9),true,(17201/125000)⟩⟩, .regular ⟨.polynomial 81,[21, 361, 383, 45, 38],⟨areaIndex (2,4,8),true,(110677/500000)⟩⟩,
   .regular ⟨.polynomial 64,[0, 360, 52, 362, 36],⟨areaIndex (4,5,8),true,(35949/250000)⟩⟩, .regular ⟨.polynomial 82,[51, 11, 17, 397, 19, 22, 355],⟨areaIndex (1,5,9),true,(296581/500000)⟩⟩,
   .regular ⟨.polynomial 21,[27, 376, 8, 15, 372, 5, 33],⟨areaIndex (2,5,9),true,(54643/100000)⟩⟩, .regular ⟨.polynomial 21,[28, 377, 9, 16, 373, 6, 343],⟨areaIndex (1,3,7),true,(204453/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[10, 23, 1, 51, 374, 6, 311],⟨areaIndex (1,8,9),true,(339349/1000000)⟩⟩, .regular ⟨.polynomial 84,[372, 0, 370, 3, 57, 379, 351],⟨areaIndex (5,7,8),true,(120687/500000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 58, 368, 55, 390, 31, 348],⟨areaIndex (0,3,8),true,(118573/500000)⟩⟩, .regular ⟨.polynomial 72,[49, 59, 47, 56, 0, 374, 314],⟨areaIndex (0,7,8),true,(255467/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(255467/1000000)⟩, ⟨areaIndex (0,3,8),true,(118573/500000)⟩, ⟨areaIndex (5,7,8),true,(120687/500000)⟩,
   ⟨areaIndex (1,8,9),true,(339349/1000000)⟩, ⟨areaIndex (1,3,7),true,(204453/1000000)⟩, ⟨areaIndex (2,5,9),true,(54643/100000)⟩,
   ⟨areaIndex (1,5,9),true,(296581/500000)⟩, ⟨areaIndex (4,5,8),true,(35949/250000)⟩, ⟨areaIndex (2,4,8),true,(110677/500000)⟩,
   ⟨areaIndex (2,7,9),true,(17201/125000)⟩, ⟨areaIndex (1,5,8),true,(176369/500000)⟩, ⟨areaIndex (1,5,7),true,(180709/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 85,[16, 60, 370, 58, 76, 33, 350],⟨areaIndex (1,3,8),true,(240683/1000000)⟩⟩, .regular ⟨.polynomial 48,[5, 61, 49, 59, 0, 376, 316],⟨areaIndex (1,7,8),true,(45213/200000)⟩⟩,
   .regular ⟨.polynomial 49,[37, 60, 384, 35, 17, 377, 350],⟨areaIndex (1,3,7),true,(214357/1000000)⟩⟩, .regular ⟨.polynomial 66,[35, 10, 36, 395, 60, 373, 361],⟨areaIndex (2,4,8),true,(242439/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[26, 54, 24],⟨areaIndex (0,2,3),true,(160377/250000)⟩⟩, .regular ⟨.polynomial 52,[27, 5, 378],⟨areaIndex (0,2,8),true,(531893/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 18, 374],⟨areaIndex (0,3,5),true,(671637/1000000)⟩⟩, .regular ⟨.polynomial 26,[399, 19, 14],⟨areaIndex (0,4,5),true,(578287/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[29, 5, 28],⟨areaIndex (1,2,3),true,(575547/1000000)⟩⟩, .regular ⟨.polynomial 53,[30, 7, 382],⟨areaIndex (1,2,8),true,(246801/500000)⟩⟩,
   .regular ⟨.polynomial 75,[9, 20, 378],⟨areaIndex (1,3,5),true,(686421/1000000)⟩⟩, .regular ⟨.polynomial 76,[7, 71, 18],⟨areaIndex (2,4,5),true,(793607/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(793607/1000000)⟩, ⟨areaIndex (1,3,5),true,(686421/1000000)⟩, ⟨areaIndex (1,2,8),true,(246801/500000)⟩,
   ⟨areaIndex (1,2,3),true,(575547/1000000)⟩, ⟨areaIndex (0,4,5),true,(578287/1000000)⟩, ⟨areaIndex (0,3,5),true,(671637/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(531893/1000000)⟩, ⟨areaIndex (0,2,3),true,(160377/250000)⟩, ⟨areaIndex (2,4,8),true,(242439/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(214357/1000000)⟩, ⟨areaIndex (1,7,8),true,(45213/200000)⟩, ⟨areaIndex (1,3,8),true,(240683/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 28,[387, 385, 14],⟨areaIndex (2,5,8),true,(213687/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (1,2,5),true,(575547/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (0,2,5),true,(578287/1000000)⟩⟩, .regular ⟨.polynomial 33,[32],⟨areaIndex (2,4,5),false,(108521/125000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(206393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[374, 24, 29, 409, 378, 377],⟨areaIndex (0,2,8),false,(705533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[375, 25, 30, 410, 422, 34, 7],⟨areaIndex (1,3,8),true,(246279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[376, 26, 31, 411, 14, 36, 52],⟨areaIndex (2,3,8),true,(76213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[377, 27, 32, 412, 38, 389, 34],⟨areaIndex (3,8,9),true,(160051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[375, 30, 403, 42, 425, 16, 39],⟨areaIndex (0,3,7),true,(18867/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[337, 390, 9, 2, 427, 426, 424],⟨areaIndex (0,1,8),true,(129871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[338, 391, 10, 3, 338],⟨areaIndex (2,3,8),false,(193313/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(193313/500000)⟩, ⟨areaIndex (0,1,8),true,(129871/1000000)⟩, ⟨areaIndex (0,3,7),true,(18867/62500)⟩,
   ⟨areaIndex (3,8,9),true,(160051/1000000)⟩, ⟨areaIndex (2,3,8),true,(76213/250000)⟩, ⟨areaIndex (1,3,8),true,(246279/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(705533/1000000)⟩, ⟨areaIndex (2,3,4),false,(206393/1000000)⟩, ⟨areaIndex (2,4,5),false,(108521/125000)⟩,
   ⟨areaIndex (0,2,5),true,(578287/1000000)⟩, ⟨areaIndex (1,2,5),true,(575547/1000000)⟩, ⟨areaIndex (2,5,8),true,(213687/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[8, 31, 11, 20, 9, 16],⟨areaIndex (0,5,8),true,(47557/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 32, 12, 21, 9],⟨areaIndex (2,5,8),false,(481933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 28, 399, 401, 11, 20],⟨areaIndex (0,2,7),true,(107117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[1, 29, 400, 402, 389, 20, 28],⟨areaIndex (0,3,7),false,(175203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,8, false⟩,[2, 30, 401, 403, 10, 3],⟨areaIndex (0,7,8),false,(179909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 31, 402, 404, 15, 19],⟨areaIndex (1,2,7),true,(51579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,3, false⟩,[4, 32, 403, 405, 386, 19, 11],⟨areaIndex (1,3,7),false,(30771/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 33, 404, 406, 64, 11],⟨areaIndex (2,3,7),true,(42151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 34, 405, 407, 410, 46, 11],⟨areaIndex (3,7,9),true,(15003/100000)⟩⟩, .regular ⟨.polynomial 36,[6, 11, 1],⟨areaIndex (0,2,3),true,(726861/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 31, 2],⟨areaIndex (1,2,3),true,(157857/250000)⟩⟩, .regular ⟨.polynomial 86,[335, 36, 12, 13, 6],⟨areaIndex (0,1,3),true,(175537/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(175537/1000000)⟩, ⟨areaIndex (1,2,3),true,(157857/250000)⟩, ⟨areaIndex (0,2,3),true,(726861/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(15003/100000)⟩, ⟨areaIndex (2,3,7),true,(42151/200000)⟩, ⟨areaIndex (1,3,7),false,(30771/125000)⟩,
   ⟨areaIndex (1,2,7),true,(51579/250000)⟩, ⟨areaIndex (0,7,8),false,(179909/500000)⟩, ⟨areaIndex (0,3,7),false,(175203/500000)⟩,
   ⟨areaIndex (0,2,7),true,(107117/500000)⟩, ⟨areaIndex (2,5,8),false,(481933/1000000)⟩, ⟨areaIndex (0,5,8),true,(47557/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 87,[1, 418, 6, 51, 390],⟨areaIndex (1,3,7),true,(224223/1000000)⟩⟩, .regular ⟨.polynomial 87,[391, 6, 2, 419, 7],⟨areaIndex (1,3,9),false,(165671/500000)⟩⟩,
   .regular ⟨.polynomial 88,[10, 0, 2, 5, 1],⟨areaIndex (0,3,9),false,(200177/500000)⟩⟩, .regular ⟨.polynomial 69,[5, 409, 40, 56, 15],⟨areaIndex (0,3,4),true,(255703/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 409, 0, 418, 23],⟨areaIndex (0,3,9),true,(22137/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(22137/50000)⟩, ⟨areaIndex (0,3,4),true,(255703/1000000)⟩, ⟨areaIndex (0,3,9),false,(200177/500000)⟩,
   ⟨areaIndex (1,3,9),false,(165671/500000)⟩, ⟨areaIndex (1,3,7),true,(224223/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,3,9)) (low := (22137/50000))
    (high := (200177/500000)) hb33
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpppStage0
