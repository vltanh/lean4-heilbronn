module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((464271/1000000),(881577/1000000)), ((607571/1000000),(907/1000)), ((21139/200000),(413619/500000)), ((607571/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((206271/500000),(855381/1000000)), ((4809/40000),(292319/500000)), ((39739/200000),(337849/500000)), ((304799/1000000),(384607/500000)), ((71/100),(1)), ((119863/1000000),(600651/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(285804368491/500000000000)⟩, ⟨areaIndex (2,4,9),false,(46944252061/62500000000)⟩, ⟨areaIndex (2,3,5),false,(956822797/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(107619679/125000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(233017149591/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(690786868521/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(875063764443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,9),false,(150223384389/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(607571/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(584292161/5000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (285804368491/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (46944252061/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956822797/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (107619679/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[1, 13])] (233017149591/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (690786868521/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (875063764443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (150223384389/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (607571/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (584292161/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 2 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 1 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 7 0 2 3 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 1 2 3 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,1,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,1,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (4,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 4 3 5 7 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,2,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,4,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,7,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 59, 31],⟨areaIndex (0,3,7),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 1,[12, 59, 55],⟨areaIndex (2,3,8),false,(352323/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 39, 36],⟨areaIndex (4,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[5, 34, 29],⟨areaIndex (3,5,7),false,(770823/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 50, 61, 58, 12],⟨areaIndex (0,2,8),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 5,[72, 37, 65, 50, 16],⟨areaIndex (1,2,5),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 31, 1, 37, 4],⟨areaIndex (0,2,7),true,(106767/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 35, 38, 36, 10],⟨areaIndex (2,5,7),true,(52551/500000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 38, 62, 40, 19],⟨areaIndex (3,5,8),true,(101599/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 32, 43, 36, 6],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 45, 57, 46, 22],⟨areaIndex (4,7,9),true,(15059/125000)⟩⟩, .regular ⟨.polynomial 11,[3, 65, 25, 73, 36, 66, 10],⟨areaIndex (2,5,8),true,(5887/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5887/50000)⟩, ⟨areaIndex (4,7,9),true,(15059/125000)⟩, ⟨areaIndex (1,2,8),true,(19871/200000)⟩,
   ⟨areaIndex (3,5,8),true,(101599/1000000)⟩, ⟨areaIndex (2,5,7),true,(52551/500000)⟩, ⟨areaIndex (0,2,7),true,(106767/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(101599/1000000)⟩, ⟨areaIndex (0,2,8),true,(114959/1000000)⟩, ⟨areaIndex (3,5,7),false,(770823/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(104461/200000)⟩, ⟨areaIndex (2,3,8),false,(352323/500000)⟩, ⟨areaIndex (0,3,7),false,(352323/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 59, 40, 65, 43, 62, 21],⟨areaIndex (3,4,7),true,(28171/250000)⟩⟩, .regular ⟨.polynomial 13,[48, 74, 60, 57, 76, 41, 14],⟨areaIndex (0,1,7),true,(51817/500000)⟩⟩,
   .regular ⟨.polynomial 14,[76, 28, 44, 63, 68, 6, 10],⟨areaIndex (0,2,8),true,(130073/1000000)⟩⟩, .regular ⟨.polynomial 15,[60, 29, 56, 40, 9, 34, 17],⟨areaIndex (1,7,8),true,(48023/500000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 63, 51],⟨areaIndex (0,1,9),true,(144817/500000)⟩⟩, .regular ⟨.polynomial 17,[28, 10, 48],⟨areaIndex (0,3,7),false,(690879/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 69, 45],⟨areaIndex (0,2,4),true,(316073/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 56, 46],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 48, 7],⟨areaIndex (2,3,4),true,(74671/250000)⟩⟩, .regular ⟨.polynomial 21,[48, 9, 37],⟨areaIndex (2,4,5),true,(15187/50000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 46, 11],⟨areaIndex (2,4,9),true,(38309/125000)⟩⟩, .regular ⟨.polynomial 23,[14, 42, 37],⟨areaIndex (3,5,7),true,(287599/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(287599/1000000)⟩, ⟨areaIndex (2,4,9),true,(38309/125000)⟩, ⟨areaIndex (2,4,5),true,(15187/50000)⟩,
   ⟨areaIndex (2,3,4),true,(74671/250000)⟩, ⟨areaIndex (1,2,4),true,(57071/200000)⟩, ⟨areaIndex (0,2,4),true,(316073/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(690879/1000000)⟩, ⟨areaIndex (0,1,9),true,(144817/500000)⟩, ⟨areaIndex (1,7,8),true,(48023/500000)⟩,
   ⟨areaIndex (0,2,8),true,(130073/1000000)⟩, ⟨areaIndex (0,1,7),true,(51817/500000)⟩, ⟨areaIndex (3,4,7),true,(28171/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[90],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,9),false,(34813/50000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(86691/125000)⟩⟩, .regular ⟨.polynomial 26,[72],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 27,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[61],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (2,3,4),false,(34813/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[43, 66, 78, 17, 96, 35],⟨areaIndex (1,4,7),false,(659761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[41, 56, 79, 25, 88, 11, 52],⟨areaIndex (3,4,7),true,(123903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[15, 52, 81, 87, 85, 55, 50],⟨areaIndex (4,5,8),true,(118037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[2, 49, 18, 71, 72, 54, 52],⟨areaIndex (3,8,9),true,(59609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 2, 63, 66, 97, 16],⟨areaIndex (0,2,7),true,(33729/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(33729/250000)⟩, ⟨areaIndex (3,8,9),true,(59609/500000)⟩, ⟨areaIndex (4,5,8),true,(118037/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(123903/1000000)⟩, ⟨areaIndex (1,4,7),false,(659761/1000000)⟩, ⟨areaIndex (2,3,4),false,(34813/50000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),false,(86691/125000)⟩, ⟨areaIndex (2,4,9),false,(34813/50000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 3, 64, 67, 47, 92],⟨areaIndex (0,3,7),false,(637109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 4, 65, 68, 47, 12],⟨areaIndex (0,4,7),false,(737603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 5, 66, 69, 70, 16],⟨areaIndex (2,5,7),true,(33317/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 6, 67, 70, 10, 61],⟨areaIndex (3,5,7),false,(652281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 7, 68, 71, 13, 10],⟨areaIndex (4,5,7),false,(549131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 32, 29, 71, 108, 107, 105],⟨areaIndex (0,1,8),true,(23429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[42, 55, 66, 67, 109, 0, 25],⟨areaIndex (0,1,7),true,(3223/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[43, 56, 67, 68, 22, 64, 63],⟨areaIndex (3,4,7),true,(1976/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 58, 63, 35, 110, 108, 1],⟨areaIndex (0,1,8),true,(62557/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 59, 64, 36, 107, 105, 9],⟨areaIndex (0,2,8),true,(185217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 60, 65, 37, 78, 7],⟨areaIndex (2,5,8),true,(23941/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 61, 62, 13, 27, 19, 90],⟨areaIndex (1,2,8),true,(157077/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(157077/1000000)⟩, ⟨areaIndex (2,5,8),true,(23941/200000)⟩, ⟨areaIndex (0,2,8),true,(185217/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(62557/500000)⟩, ⟨areaIndex (3,4,7),true,(1976/15625)⟩, ⟨areaIndex (0,1,7),true,(3223/25000)⟩,
   ⟨areaIndex (0,1,8),true,(23429/200000)⟩, ⟨areaIndex (4,5,7),false,(549131/1000000)⟩, ⟨areaIndex (3,5,7),false,(652281/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(33317/250000)⟩, ⟨areaIndex (0,4,7),false,(737603/1000000)⟩, ⟨areaIndex (0,3,7),false,(637109/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[3, 102, 87],⟨areaIndex (0,1,3),true,(155557/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 96, 84],⟨areaIndex (0,1,9),true,(7873/25000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 101, 77],⟨areaIndex (0,2,4),true,(371217/1000000)⟩⟩, .regular ⟨.polynomial 32,[105, 97, 16],⟨areaIndex (0,3,9),true,(152609/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 89, 79],⟨areaIndex (1,2,4),true,(343077/1000000)⟩⟩, .regular ⟨.polynomial 34,[84, 81, 9],⟨areaIndex (2,3,4),true,(19529/62500)⟩⟩,
   .regular ⟨.polynomial 35,[81, 7, 20],⟨areaIndex (2,4,5),true,(165371/500000)⟩⟩, .regular ⟨.polynomial 36,[21, 70, 69],⟨areaIndex (4,5,7),true,(304037/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[88, 84, 87, 1, 25],⟨areaIndex (2,5,7),true,(219/1600)⟩⟩, .regular ⟨.polynomial 37,[117, 79, 109, 89, 30],⟨areaIndex (0,3,5),true,(52767/500000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 112, 72, 120, 83, 0, 21],⟨areaIndex (2,5,8),true,(136689/1000000)⟩⟩, .regular ⟨.polynomial 13,[94, 8, 106, 6, 9, 87, 33],⟨areaIndex (0,1,7),true,(2148/15625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2148/15625)⟩, ⟨areaIndex (2,5,8),true,(136689/1000000)⟩, ⟨areaIndex (0,3,5),true,(52767/500000)⟩,
   ⟨areaIndex (2,5,7),true,(219/1600)⟩, ⟨areaIndex (4,5,7),true,(304037/1000000)⟩, ⟨areaIndex (2,4,5),true,(165371/500000)⟩,
   ⟨areaIndex (2,3,4),true,(19529/62500)⟩, ⟨areaIndex (1,2,4),true,(343077/1000000)⟩, ⟨areaIndex (0,3,9),true,(152609/500000)⟩,
   ⟨areaIndex (0,2,4),true,(371217/1000000)⟩, ⟨areaIndex (0,1,9),true,(7873/25000)⟩, ⟨areaIndex (0,1,3),true,(155557/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[36, 87, 74, 6, 51, 88, 33],⟨areaIndex (3,7,8),true,(9409/100000)⟩⟩, .regular ⟨.polynomial 16,[1, 108, 96],⟨areaIndex (0,1,9),true,(20217/62500)⟩⟩,
   .regular ⟨.polynomial 39,[93, 87, 1],⟨areaIndex (2,3,8),true,(28009/100000)⟩⟩, .regular ⟨.polynomial 21,[90, 4, 29],⟨areaIndex (2,4,5),true,(173863/500000)⟩⟩,
   .regular ⟨.polynomial 24,[15],⟨areaIndex (0,3,4),false,(344443/500000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(326137/500000)⟩⟩,
   .regular ⟨.polynomial 28,[12],⟨areaIndex (2,4,5),false,(42971/62500)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(326137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[79, 5, 122, 22, 10, 100],⟨areaIndex (3,5,8),true,(52827/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[32, 8, 117, 123, 121, 91, 13],⟨areaIndex (4,5,8),true,(24761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[32, 85, 118, 121, 18, 90, 88],⟨areaIndex (3,8,9),true,(119757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[78, 98, 108, 23, 77, 5],⟨areaIndex (2,8,9),false,(551767/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(551767/1000000)⟩, ⟨areaIndex (3,8,9),true,(119757/1000000)⟩, ⟨areaIndex (4,5,8),true,(24761/200000)⟩,
   ⟨areaIndex (3,5,8),true,(52827/500000)⟩, ⟨areaIndex (2,3,4),false,(326137/500000)⟩, ⟨areaIndex (2,4,5),false,(42971/62500)⟩,
   ⟨areaIndex (2,4,9),false,(326137/500000)⟩, ⟨areaIndex (0,3,4),false,(344443/500000)⟩, ⟨areaIndex (2,4,5),true,(173863/500000)⟩,
   ⟨areaIndex (2,3,8),true,(28009/100000)⟩, ⟨areaIndex (0,1,9),true,(20217/62500)⟩, ⟨areaIndex (3,7,8),true,(9409/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 28, 100, 103, 134, 21],⟨areaIndex (0,2,7),true,(37969/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 29, 101, 104, 84, 129],⟨areaIndex (0,3,7),false,(155003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 30, 102, 105, 84, 9],⟨areaIndex (0,4,7),false,(361877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 31, 103, 106, 46, 97],⟨areaIndex (3,5,7),false,(19847/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 32, 104, 107, 9, 46],⟨areaIndex (4,5,7),false,(53511/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 90, 101, 102, 23, 98, 97],⟨areaIndex (3,4,7),true,(12999/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 92, 17, 9, 29, 142, 18],⟨areaIndex (0,1,8),true,(132337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 93, 18, 10, 141, 139, 6],⟨areaIndex (0,2,8),true,(477/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 94, 95, 10, 27, 52, 123],⟨areaIndex (1,2,8),true,(42197/250000)⟩⟩, .regular ⟨.polynomial 29,[2, 135, 120],⟨areaIndex (0,1,3),true,(318337/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 133, 109],⟨areaIndex (0,2,4),true,(471/1250)⟩⟩, .regular ⟨.polynomial 32,[137, 129, 12],⟨areaIndex (0,3,9),true,(305757/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(305757/1000000)⟩, ⟨areaIndex (0,2,4),true,(471/1250)⟩, ⟨areaIndex (0,1,3),true,(318337/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(42197/250000)⟩, ⟨areaIndex (0,2,8),true,(477/2500)⟩, ⟨areaIndex (0,1,8),true,(132337/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12999/100000)⟩, ⟨areaIndex (4,5,7),false,(53511/100000)⟩, ⟨areaIndex (3,5,7),false,(19847/31250)⟩,
   ⟨areaIndex (0,4,7),false,(361877/500000)⟩, ⟨areaIndex (0,3,7),false,(155003/250000)⟩, ⟨areaIndex (0,2,7),true,(37969/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 33,[3, 121, 111],⟨areaIndex (1,2,4),true,(88697/250000)⟩⟩, .regular ⟨.polynomial 34,[116, 113, 7],⟨areaIndex (2,3,4),true,(31599/100000)⟩⟩,
   .regular ⟨.polynomial 35,[113, 27, 16],⟨areaIndex (2,4,5),true,(176747/500000)⟩⟩, .regular ⟨.polynomial 40,[18, 26, 101],⟨areaIndex (3,5,7),true,(36593/125000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 103, 102],⟨areaIndex (4,5,7),true,(61961/200000)⟩⟩, .regular ⟨.polynomial 7,[121, 117, 120, 2, 21],⟨areaIndex (2,5,7),true,(149349/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[154, 122, 32, 62, 95],⟨areaIndex (0,2,5),true,(94919/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 113, 143, 123, 24],⟨areaIndex (0,3,5),true,(106713/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 146, 106, 154, 117, 0, 18],⟨areaIndex (2,5,8),true,(71253/500000)⟩⟩, .regular ⟨.polynomial 13,[128, 10, 140, 8, 31, 121, 27],⟨areaIndex (0,1,7),true,(37607/250000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 121, 108, 8, 25, 122, 27],⟨areaIndex (3,7,8),true,(12079/125000)⟩⟩, .regular ⟨.polynomial 16,[1, 142, 130],⟨areaIndex (0,1,9),true,(84107/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(84107/250000)⟩, ⟨areaIndex (3,7,8),true,(12079/125000)⟩, ⟨areaIndex (0,1,7),true,(37607/250000)⟩,
   ⟨areaIndex (2,5,8),true,(71253/500000)⟩, ⟨areaIndex (0,3,5),true,(106713/1000000)⟩, ⟨areaIndex (0,2,5),true,(94919/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(149349/1000000)⟩, ⟨areaIndex (4,5,7),true,(61961/200000)⟩, ⟨areaIndex (3,5,7),true,(36593/125000)⟩,
   ⟨areaIndex (2,4,5),true,(176747/500000)⟩, ⟨areaIndex (2,3,4),true,(31599/100000)⟩, ⟨areaIndex (1,2,4),true,(88697/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[127, 121, 1],⟨areaIndex (2,3,8),true,(35329/125000)⟩⟩, .regular ⟨.polynomial 21,[124, 4, 27],⟨areaIndex (2,4,5),true,(359311/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (0,3,4),false,(681663/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(640689/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14],⟨areaIndex (2,4,5),false,(68401/100000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(640689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[113, 5, 156, 22, 10, 134],⟨areaIndex (3,5,8),true,(10633/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[29, 8, 151, 157, 155, 125, 14],⟨areaIndex (4,5,8),true,(1569/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[29, 119, 152, 155, 20, 124, 122],⟨areaIndex (3,8,9),true,(60169/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[112, 132, 142, 24, 111, 5],⟨areaIndex (2,8,9),false,(542959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 28, 134, 137, 168, 23],⟨areaIndex (0,2,7),true,(155433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 29, 135, 138, 118, 163],⟨areaIndex (0,3,7),false,(307559/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(307559/500000)⟩, ⟨areaIndex (0,2,7),true,(155433/1000000)⟩, ⟨areaIndex (2,8,9),false,(542959/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(60169/500000)⟩, ⟨areaIndex (4,5,8),true,(1569/12500)⟩, ⟨areaIndex (3,5,8),true,(10633/100000)⟩,
   ⟨areaIndex (2,3,4),false,(640689/1000000)⟩, ⟨areaIndex (2,4,5),false,(68401/100000)⟩, ⟨areaIndex (2,4,9),false,(640689/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(681663/1000000)⟩, ⟨areaIndex (2,4,5),true,(359311/1000000)⟩, ⟨areaIndex (2,3,8),true,(35329/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 30, 136, 139, 118, 9],⟨areaIndex (0,4,7),false,(71997/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 31, 137, 140, 80, 131],⟨areaIndex (3,5,7),false,(157547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 32, 138, 141, 9, 80],⟨areaIndex (4,5,7),false,(132463/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 124, 135, 136, 25, 132, 131],⟨areaIndex (3,4,7),true,(65597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 126, 17, 9, 30, 176, 18],⟨areaIndex (0,1,8),true,(135943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 127, 18, 10, 175, 22, 6],⟨areaIndex (0,2,8),true,(96769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 128, 129, 10, 29, 86, 157],⟨areaIndex (1,2,8),true,(42899/250000)⟩⟩, .regular ⟨.polynomial 29,[2, 169, 154],⟨areaIndex (0,1,3),true,(321943/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 167, 143],⟨areaIndex (0,2,4),true,(189769/500000)⟩⟩, .regular ⟨.polynomial 32,[171, 163, 12],⟨areaIndex (0,3,9),true,(153169/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 155, 145],⟨areaIndex (1,2,4),true,(89399/250000)⟩⟩, .regular ⟨.polynomial 34,[150, 147, 7],⟨areaIndex (2,3,4),true,(158597/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(158597/500000)⟩, ⟨areaIndex (1,2,4),true,(89399/250000)⟩, ⟨areaIndex (0,3,9),true,(153169/500000)⟩,
   ⟨areaIndex (0,2,4),true,(189769/500000)⟩, ⟨areaIndex (0,1,3),true,(321943/1000000)⟩, ⟨areaIndex (1,2,8),true,(42899/250000)⟩,
   ⟨areaIndex (0,2,8),true,(96769/500000)⟩, ⟨areaIndex (0,1,8),true,(135943/1000000)⟩, ⟨areaIndex (3,4,7),true,(65597/500000)⟩,
   ⟨areaIndex (4,5,7),false,(132463/250000)⟩, ⟨areaIndex (3,5,7),false,(157547/250000)⟩, ⟨areaIndex (0,4,7),false,(71997/100000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[147, 27, 16],⟨areaIndex (2,4,5),true,(180513/500000)⟩⟩, .regular ⟨.polynomial 40,[18, 26, 135],⟨areaIndex (3,5,7),true,(147981/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 137, 136],⟨areaIndex (4,5,7),true,(1947/6250)⟩⟩, .regular ⟨.polynomial 7,[155, 151, 154, 2, 21],⟨areaIndex (2,5,7),true,(153143/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[188, 156, 32, 96, 129],⟨areaIndex (0,2,5),true,(95251/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 147, 177, 157, 24],⟨areaIndex (0,3,5),true,(26827/250000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 180, 140, 188, 151, 0, 18],⟨areaIndex (2,5,8),true,(144303/1000000)⟩⟩, .regular ⟨.polynomial 13,[162, 10, 174, 8, 31, 155, 27],⟨areaIndex (0,1,7),true,(77917/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 155, 142, 8, 25, 156, 27],⟨areaIndex (3,7,8),true,(97823/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 176, 164],⟨areaIndex (0,1,9),true,(170917/500000)⟩⟩,
   .regular ⟨.polynomial 39,[161, 155, 1],⟨areaIndex (2,3,8),true,(283823/1000000)⟩⟩, .regular ⟨.polynomial 21,[158, 4, 27],⟨areaIndex (2,4,5),true,(362823/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(362823/1000000)⟩, ⟨areaIndex (2,3,8),true,(283823/1000000)⟩, ⟨areaIndex (0,1,9),true,(170917/500000)⟩,
   ⟨areaIndex (3,7,8),true,(97823/1000000)⟩, ⟨areaIndex (0,1,7),true,(77917/500000)⟩, ⟨areaIndex (2,5,8),true,(144303/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(26827/250000)⟩, ⟨areaIndex (0,2,5),true,(95251/1000000)⟩, ⟨areaIndex (2,5,7),true,(153143/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(1947/6250)⟩, ⟨areaIndex (3,5,7),true,(147981/500000)⟩, ⟨areaIndex (2,4,5),true,(180513/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[16],⟨areaIndex (0,3,4),false,(678057/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(637177/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14],⟨areaIndex (2,4,5),false,(341403/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(637177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[147, 5, 190, 22, 10, 168],⟨areaIndex (3,5,8),true,(53331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[29, 8, 185, 191, 189, 159, 14],⟨areaIndex (4,5,8),true,(63019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[29, 153, 186, 189, 20, 158, 156],⟨areaIndex (3,8,9),true,(120557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[146, 166, 176, 24, 145, 5],⟨areaIndex (2,8,9),false,(540289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 28, 168, 171, 202, 23],⟨areaIndex (0,2,7),true,(156689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 29, 169, 172, 152, 197],⟨areaIndex (0,3,7),false,(613599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 30, 170, 173, 152, 9],⟨areaIndex (0,4,7),false,(718589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 31, 171, 174, 114, 165],⟨areaIndex (3,5,7),false,(314331/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(314331/500000)⟩, ⟨areaIndex (0,4,7),false,(718589/1000000)⟩, ⟨areaIndex (0,3,7),false,(613599/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(156689/1000000)⟩, ⟨areaIndex (2,8,9),false,(540289/1000000)⟩, ⟨areaIndex (3,8,9),true,(120557/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(63019/500000)⟩, ⟨areaIndex (3,5,8),true,(53331/500000)⟩, ⟨areaIndex (2,3,4),false,(637177/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(341403/500000)⟩, ⟨areaIndex (2,4,9),false,(637177/1000000)⟩, ⟨areaIndex (0,3,4),false,(678057/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 32, 172, 175, 9, 114],⟨areaIndex (4,5,7),false,(528149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 158, 169, 170, 25, 166, 165],⟨areaIndex (3,4,7),true,(13159/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 160, 17, 9, 30, 210, 18],⟨areaIndex (0,1,8),true,(137529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 161, 18, 10, 209, 22, 6],⟨areaIndex (0,2,8),true,(194249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 162, 163, 10, 29, 120, 191],⟨areaIndex (1,2,8),true,(172343/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 203, 188],⟨areaIndex (0,1,3),true,(323529/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 201, 177],⟨areaIndex (0,2,4),true,(380249/1000000)⟩⟩, .regular ⟨.polynomial 32,[205, 197, 12],⟨areaIndex (0,3,9),true,(306557/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 189, 179],⟨areaIndex (1,2,4),true,(358343/1000000)⟩⟩, .regular ⟨.polynomial 34,[184, 181, 7],⟨areaIndex (2,3,4),true,(31759/100000)⟩⟩,
   .regular ⟨.polynomial 35,[181, 27, 16],⟨areaIndex (2,4,5),true,(363341/1000000)⟩⟩, .regular ⟨.polynomial 40,[18, 26, 169],⟨areaIndex (3,5,7),true,(59497/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(59497/200000)⟩, ⟨areaIndex (2,4,5),true,(363341/1000000)⟩, ⟨areaIndex (2,3,4),true,(31759/100000)⟩,
   ⟨areaIndex (1,2,4),true,(358343/1000000)⟩, ⟨areaIndex (0,3,9),true,(306557/1000000)⟩, ⟨areaIndex (0,2,4),true,(380249/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(323529/1000000)⟩, ⟨areaIndex (1,2,8),true,(172343/1000000)⟩, ⟨areaIndex (0,2,8),true,(194249/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(137529/1000000)⟩, ⟨areaIndex (3,4,7),true,(13159/100000)⟩, ⟨areaIndex (4,5,7),false,(528149/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[18, 171, 170],⟨areaIndex (4,5,7),true,(156019/500000)⟩⟩, .regular ⟨.polynomial 42,[202, 185, 4, 188, 21],⟨areaIndex (1,2,7),true,(2907/31250)⟩⟩,
   .regular ⟨.polynomial 7,[190, 186, 189, 3, 22],⟨areaIndex (2,5,7),true,(6173/40000)⟩⟩, .regular ⟨.polynomial 41,[223, 191, 33, 131, 164],⟨areaIndex (0,2,5),true,(47709/500000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 182, 212, 192, 25],⟨areaIndex (0,3,5),true,(336/3125)⟩⟩, .regular ⟨.polynomial 11,[2, 215, 175, 223, 186, 0, 19],⟨areaIndex (2,5,8),true,(18109/125000)⟩⟩,
   .regular ⟨.polynomial 13,[197, 11, 209, 9, 32, 190, 28],⟨areaIndex (0,1,7),true,(78847/500000)⟩⟩, .regular ⟨.polynomial 38,[7, 190, 177, 9, 26, 191, 28],⟨areaIndex (3,7,8),true,(49151/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 211, 199],⟨areaIndex (0,1,9),true,(171847/500000)⟩⟩, .regular ⟨.polynomial 43,[7, 205, 196],⟨areaIndex (1,2,3),true,(17439/62500)⟩⟩,
   .regular ⟨.polynomial 39,[197, 191, 2],⟨areaIndex (2,3,8),true,(142151/500000)⟩⟩, .regular ⟨.polynomial 21,[194, 5, 29],⟨areaIndex (2,4,5),true,(36391/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(36391/100000)⟩, ⟨areaIndex (2,3,8),true,(142151/500000)⟩, ⟨areaIndex (1,2,3),true,(17439/62500)⟩,
   ⟨areaIndex (0,1,9),true,(171847/500000)⟩, ⟨areaIndex (3,7,8),true,(49151/500000)⟩, ⟨areaIndex (0,1,7),true,(78847/500000)⟩,
   ⟨areaIndex (2,5,8),true,(18109/125000)⟩, ⟨areaIndex (0,3,5),true,(336/3125)⟩, ⟨areaIndex (0,2,5),true,(47709/500000)⟩,
   ⟨areaIndex (2,5,7),true,(6173/40000)⟩, ⟨areaIndex (1,2,7),true,(2907/31250)⟩, ⟨areaIndex (4,5,7),true,(156019/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[18],⟨areaIndex (0,3,4),false,(676471/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(63609/100000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(17439/62500)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(68241/100000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(63609/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[184, 6, 227, 25, 12, 205],⟨areaIndex (3,5,8),true,(106787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[32, 10, 222, 228, 226, 196, 17],⟨areaIndex (4,5,8),true,(63099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[32, 190, 223, 226, 23, 195, 193],⟨areaIndex (3,8,9),true,(60319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[183, 203, 213, 27, 182, 6],⟨areaIndex (2,8,9),false,(539463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 31, 205, 208, 239, 26],⟨areaIndex (0,2,7),true,(157061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 32, 206, 209, 189, 234],⟨areaIndex (0,3,7),false,(306563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 33, 207, 210, 189, 10],⟨areaIndex (0,4,7),false,(71809/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(71809/100000)⟩, ⟨areaIndex (0,3,7),false,(306563/500000)⟩, ⟨areaIndex (0,2,7),true,(157061/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(539463/1000000)⟩, ⟨areaIndex (3,8,9),true,(60319/500000)⟩, ⟨areaIndex (4,5,8),true,(63099/500000)⟩,
   ⟨areaIndex (3,5,8),true,(106787/1000000)⟩, ⟨areaIndex (2,3,4),false,(63609/100000)⟩, ⟨areaIndex (2,4,5),false,(68241/100000)⟩,
   ⟨areaIndex (1,2,5),true,(17439/62500)⟩, ⟨areaIndex (2,4,9),false,(63609/100000)⟩, ⟨areaIndex (0,3,4),false,(676471/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 34, 208, 211, 14, 27],⟨areaIndex (1,2,7),true,(46593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 35, 209, 212, 152, 203],⟨areaIndex (3,5,7),false,(314093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 36, 210, 213, 10, 152],⟨areaIndex (4,5,7),false,(105521/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 196, 207, 208, 29, 204, 203],⟨areaIndex (3,4,7),true,(131717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 198, 20, 10, 34, 248, 21],⟨areaIndex (0,1,8),true,(69063/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 199, 21, 11, 247, 25, 7],⟨areaIndex (0,2,8),true,(97257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 200, 201, 11, 33, 15, 5],⟨areaIndex (1,2,8),true,(86341/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 241, 226],⟨areaIndex (0,1,3),true,(162063/500000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 239, 215],⟨areaIndex (0,2,4),true,(190257/500000)⟩⟩, .regular ⟨.polynomial 32,[243, 235, 13],⟨areaIndex (0,3,9),true,(153319/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 230, 221],⟨areaIndex (1,2,3),true,(139593/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 228, 218],⟨areaIndex (1,2,4),true,(179341/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(179341/500000)⟩, ⟨areaIndex (1,2,3),true,(139593/500000)⟩, ⟨areaIndex (0,3,9),true,(153319/500000)⟩,
   ⟨areaIndex (0,2,4),true,(190257/500000)⟩, ⟨areaIndex (0,1,3),true,(162063/500000)⟩, ⟨areaIndex (1,2,8),true,(86341/500000)⟩,
   ⟨areaIndex (0,2,8),true,(97257/500000)⟩, ⟨areaIndex (0,1,8),true,(69063/500000)⟩, ⟨areaIndex (3,4,7),true,(131717/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(105521/200000)⟩, ⟨areaIndex (3,5,7),false,(314093/500000)⟩, ⟨areaIndex (1,2,7),true,(46593/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[223, 220, 8],⟨areaIndex (2,3,4),true,(317717/1000000)⟩⟩, .regular ⟨.polynomial 35,[220, 31, 18],⟨areaIndex (2,4,5),true,(36407/100000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 30, 208],⟨areaIndex (3,5,7),true,(298089/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 210, 209],⟨areaIndex (4,5,7),true,(156099/500000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 224, 4, 227, 23],⟨areaIndex (1,2,7),true,(93259/1000000)⟩⟩, .regular ⟨.polynomial 7,[229, 225, 228, 3, 24],⟨areaIndex (2,5,7),true,(30939/200000)⟩⟩,
   .regular ⟨.polynomial 41,[262, 230, 37, 27, 203],⟨areaIndex (0,2,5),true,(95481/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 221, 251, 231, 27],⟨areaIndex (0,3,5),true,(107591/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 254, 214, 262, 225, 0, 21],⟨areaIndex (2,5,8),true,(145051/1000000)⟩⟩, .regular ⟨.polynomial 13,[236, 12, 248, 9, 36, 229, 31],⟨areaIndex (0,1,7),true,(39581/250000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 229, 216, 9, 28, 230, 30],⟨areaIndex (3,7,8),true,(24619/250000)⟩⟩, .regular ⟨.polynomial 16,[1, 250, 238],⟨areaIndex (0,1,9),true,(86081/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(86081/250000)⟩, ⟨areaIndex (3,7,8),true,(24619/250000)⟩, ⟨areaIndex (0,1,7),true,(39581/250000)⟩,
   ⟨areaIndex (2,5,8),true,(145051/1000000)⟩, ⟨areaIndex (0,3,5),true,(107591/1000000)⟩, ⟨areaIndex (0,2,5),true,(95481/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(30939/200000)⟩, ⟨areaIndex (1,2,7),true,(93259/1000000)⟩, ⟨areaIndex (4,5,7),true,(156099/500000)⟩,
   ⟨areaIndex (3,5,7),true,(298089/1000000)⟩, ⟨areaIndex (2,4,5),true,(36407/100000)⟩, ⟨areaIndex (2,3,4),true,(317717/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 43,[7, 244, 235],⟨areaIndex (1,2,3),true,(279259/1000000)⟩⟩, .regular ⟨.polynomial 39,[236, 230, 2],⟨areaIndex (2,3,8),true,(71119/250000)⟩⟩,
   .regular ⟨.polynomial 21,[233, 5, 31],⟨areaIndex (2,4,5),true,(364249/1000000)⟩⟩, .regular ⟨.polynomial 24,[19],⟨areaIndex (0,3,4),false,(337937/500000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(635751/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(279259/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(682283/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(635751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[223, 6, 266, 26, 12, 244],⟨areaIndex (3,5,8),true,(106831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[34, 10, 261, 267, 265, 235, 17],⟨areaIndex (4,5,8),true,(15781/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[34, 229, 262, 265, 24, 234, 232],⟨areaIndex (3,8,9),true,(30167/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[222, 242, 252, 28, 221, 6],⟨areaIndex (2,8,9),false,(107841/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(107841/200000)⟩, ⟨areaIndex (3,8,9),true,(30167/250000)⟩, ⟨areaIndex (4,5,8),true,(15781/125000)⟩,
   ⟨areaIndex (3,5,8),true,(106831/1000000)⟩, ⟨areaIndex (2,3,4),false,(635751/1000000)⟩, ⟨areaIndex (2,4,5),false,(682283/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(279259/1000000)⟩, ⟨areaIndex (2,4,9),false,(635751/1000000)⟩, ⟨areaIndex (0,3,4),false,(337937/500000)⟩,
   ⟨areaIndex (2,4,5),true,(364249/1000000)⟩, ⟨areaIndex (2,3,8),true,(71119/250000)⟩, ⟨areaIndex (1,2,3),true,(279259/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 32, 244, 247, 278, 27],⟨areaIndex (0,2,7),true,(157183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 33, 245, 248, 228, 273],⟨areaIndex (0,3,7),false,(306489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 34, 246, 249, 228, 10],⟨areaIndex (0,4,7),false,(358959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 35, 247, 250, 14, 27],⟨areaIndex (1,2,7),true,(2333/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 36, 248, 251, 191, 242],⟨areaIndex (3,5,7),false,(314019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 37, 249, 252, 10, 191],⟨areaIndex (4,5,7),false,(527433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 235, 246, 247, 29, 243, 242],⟨areaIndex (3,4,7),true,(65879/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 237, 20, 10, 35, 287, 21],⟨areaIndex (0,1,8),true,(4323/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 238, 21, 11, 286, 25, 7],⟨areaIndex (0,2,8),true,(38921/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 239, 240, 11, 33, 15, 5],⟨areaIndex (1,2,8),true,(34579/200000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 280, 265],⟨areaIndex (0,1,3),true,(20271/62500)⟩⟩, .regular ⟨.polynomial 31,[2, 278, 254],⟨areaIndex (0,2,4),true,(76121/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(76121/200000)⟩, ⟨areaIndex (0,1,3),true,(20271/62500)⟩, ⟨areaIndex (1,2,8),true,(34579/200000)⟩,
   ⟨areaIndex (0,2,8),true,(38921/200000)⟩, ⟨areaIndex (0,1,8),true,(4323/31250)⟩, ⟨areaIndex (3,4,7),true,(65879/500000)⟩,
   ⟨areaIndex (4,5,7),false,(527433/1000000)⟩, ⟨areaIndex (3,5,7),false,(314019/500000)⟩, ⟨areaIndex (1,2,7),true,(2333/25000)⟩,
   ⟨areaIndex (0,4,7),false,(358959/500000)⟩, ⟨areaIndex (0,3,7),false,(306489/500000)⟩, ⟨areaIndex (0,2,7),true,(157183/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 32,[282, 274, 13],⟨areaIndex (0,3,9),true,(76667/250000)⟩⟩, .regular ⟨.polynomial 44,[9, 269, 260],⟨areaIndex (1,2,3),true,(6983/25000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 267, 257],⟨areaIndex (1,2,4),true,(71779/200000)⟩⟩, .regular ⟨.polynomial 34,[262, 259, 8],⟨areaIndex (2,3,4),true,(158879/500000)⟩⟩,
   .regular ⟨.polynomial 35,[259, 31, 18],⟨areaIndex (2,4,5),true,(364299/1000000)⟩⟩, .regular ⟨.polynomial 40,[20, 30, 247],⟨areaIndex (3,5,7),true,(298307/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 249, 248],⟨areaIndex (4,5,7),true,(39031/125000)⟩⟩, .regular ⟨.polynomial 42,[5, 263, 4, 266, 23],⟨areaIndex (1,2,7),true,(1167/12500)⟩⟩,
   .regular ⟨.polynomial 7,[268, 264, 267, 3, 24],⟨areaIndex (2,5,7),true,(154811/1000000)⟩⟩, .regular ⟨.polynomial 41,[301, 269, 37, 27, 242],⟨areaIndex (0,2,5),true,(47763/500000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 260, 290, 270, 27],⟨areaIndex (0,3,5),true,(107617/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 293, 253, 301, 264, 0, 21],⟨areaIndex (2,5,8),true,(145107/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(145107/1000000)⟩, ⟨areaIndex (0,3,5),true,(107617/1000000)⟩, ⟨areaIndex (0,2,5),true,(47763/500000)⟩,
   ⟨areaIndex (2,5,7),true,(154811/1000000)⟩, ⟨areaIndex (1,2,7),true,(1167/12500)⟩, ⟨areaIndex (4,5,7),true,(39031/125000)⟩,
   ⟨areaIndex (3,5,7),true,(298307/1000000)⟩, ⟨areaIndex (2,4,5),true,(364299/1000000)⟩, ⟨areaIndex (2,3,4),true,(158879/500000)⟩,
   ⟨areaIndex (1,2,4),true,(71779/200000)⟩, ⟨areaIndex (1,2,3),true,(6983/25000)⟩, ⟨areaIndex (0,3,9),true,(76667/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 13,[275, 12, 287, 9, 36, 268, 31],⟨areaIndex (0,1,7),true,(31709/200000)⟩⟩, .regular ⟨.polynomial 38,[7, 268, 255, 9, 28, 269, 30],⟨areaIndex (3,7,8),true,(19707/200000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 289, 277],⟨areaIndex (0,1,9),true,(68909/200000)⟩⟩, .regular ⟨.polynomial 43,[7, 283, 274],⟨areaIndex (1,2,3),true,(873/3125)⟩⟩,
   .regular ⟨.polynomial 39,[275, 269, 2],⟨areaIndex (2,3,8),true,(56907/200000)⟩⟩, .regular ⟨.polynomial 21,[272, 5, 31],⟨areaIndex (2,4,5),true,(72871/200000)⟩⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (0,3,4),false,(42229/62500)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(127129/200000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(873/3125)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(341121/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(127129/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[262, 6, 305, 26, 12, 283],⟨areaIndex (3,5,8),true,(53423/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(53423/500000)⟩, ⟨areaIndex (2,3,4),false,(127129/200000)⟩, ⟨areaIndex (2,4,5),false,(341121/500000)⟩,
   ⟨areaIndex (1,2,5),true,(873/3125)⟩, ⟨areaIndex (2,4,9),false,(127129/200000)⟩, ⟨areaIndex (0,3,4),false,(42229/62500)⟩,
   ⟨areaIndex (2,4,5),true,(72871/200000)⟩, ⟨areaIndex (2,3,8),true,(56907/200000)⟩, ⟨areaIndex (1,2,3),true,(873/3125)⟩,
   ⟨areaIndex (0,1,9),true,(68909/200000)⟩, ⟨areaIndex (3,7,8),true,(19707/200000)⟩, ⟨areaIndex (0,1,7),true,(31709/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[34, 10, 300, 306, 304, 274, 17],⟨areaIndex (4,5,8),true,(126263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[34, 268, 301, 304, 24, 273, 271],⟨areaIndex (3,8,9),true,(60339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[261, 281, 291, 28, 260, 6],⟨areaIndex (2,8,9),false,(4313/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 32, 283, 286, 317, 27],⟨areaIndex (0,2,7),true,(157223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 33, 284, 287, 267, 312],⟨areaIndex (0,3,7),false,(153233/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 34, 285, 288, 267, 10],⟨areaIndex (0,4,7),false,(358931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 35, 286, 289, 14, 27],⟨areaIndex (1,2,7),true,(93381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 36, 287, 290, 230, 281],⟨areaIndex (3,5,7),false,(627991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 37, 288, 291, 10, 230],⟨areaIndex (4,5,7),false,(263689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 274, 285, 286, 29, 282, 281],⟨areaIndex (3,4,7),true,(131771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 276, 20, 10, 35, 326, 21],⟨areaIndex (0,1,8),true,(13841/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 277, 21, 11, 325, 25, 7],⟨areaIndex (0,2,8),true,(194651/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(194651/1000000)⟩, ⟨areaIndex (0,1,8),true,(13841/100000)⟩, ⟨areaIndex (3,4,7),true,(131771/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(263689/500000)⟩, ⟨areaIndex (3,5,7),false,(627991/1000000)⟩, ⟨areaIndex (1,2,7),true,(93381/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(358931/500000)⟩, ⟨areaIndex (0,3,7),false,(153233/250000)⟩, ⟨areaIndex (0,2,7),true,(157223/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(4313/8000)⟩, ⟨areaIndex (3,8,9),true,(60339/500000)⟩, ⟨areaIndex (4,5,8),true,(126263/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 278, 279, 11, 33, 15, 5],⟨areaIndex (1,2,8),true,(172999/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 319, 304],⟨areaIndex (0,1,3),true,(32441/100000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 317, 293],⟨areaIndex (0,2,4),true,(380651/1000000)⟩⟩, .regular ⟨.polynomial 32,[321, 313, 13],⟨areaIndex (0,3,9),true,(153339/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 308, 299],⟨areaIndex (1,2,3),true,(279381/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 306, 296],⟨areaIndex (1,2,4),true,(358999/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[301, 298, 8],⟨areaIndex (2,3,4),true,(317771/1000000)⟩⟩, .regular ⟨.polynomial 35,[298, 31, 18],⟨areaIndex (2,4,5),true,(36437/100000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 30, 286],⟨areaIndex (3,5,7),true,(298381/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 288, 287],⟨areaIndex (4,5,7),true,(312263/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 302, 4, 305, 23],⟨areaIndex (1,2,7),true,(467/5000)⟩⟩, .regular ⟨.polynomial 7,[307, 303, 306, 3, 24],⟨areaIndex (2,5,7),true,(4839/31250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(4839/31250)⟩, ⟨areaIndex (1,2,7),true,(467/5000)⟩, ⟨areaIndex (4,5,7),true,(312263/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(298381/1000000)⟩, ⟨areaIndex (2,4,5),true,(36437/100000)⟩, ⟨areaIndex (2,3,4),true,(317771/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(358999/1000000)⟩, ⟨areaIndex (1,2,3),true,(279381/1000000)⟩, ⟨areaIndex (0,3,9),true,(153339/500000)⟩,
   ⟨areaIndex (0,2,4),true,(380651/1000000)⟩, ⟨areaIndex (0,1,3),true,(32441/100000)⟩, ⟨areaIndex (1,2,8),true,(172999/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[340, 308, 37, 27, 281],⟨areaIndex (0,2,5),true,(19109/200000)⟩⟩, .regular ⟨.polynomial 37,[0, 299, 329, 309, 27],⟨areaIndex (0,3,5),true,(107627/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 332, 292, 340, 303, 0, 21],⟨areaIndex (2,5,8),true,(1161/8000)⟩⟩, .regular ⟨.polynomial 13,[314, 12, 326, 9, 36, 307, 31],⟨areaIndex (0,1,7),true,(79313/500000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 307, 294, 9, 28, 308, 30],⟨areaIndex (3,7,8),true,(19711/200000)⟩⟩, .regular ⟨.polynomial 16,[1, 328, 316],⟨areaIndex (0,1,9),true,(172313/500000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 322, 313],⟨areaIndex (1,2,3),true,(1397/5000)⟩⟩, .regular ⟨.polynomial 39,[314, 308, 2],⟨areaIndex (2,3,8),true,(56911/200000)⟩⟩,
   .regular ⟨.polynomial 21,[311, 5, 31],⟨areaIndex (2,4,5),true,(91097/250000)⟩⟩, .regular ⟨.polynomial 24,[19],⟨areaIndex (0,3,4),false,(67559/100000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(158903/250000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(1397/5000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(1397/5000)⟩, ⟨areaIndex (2,4,9),false,(158903/250000)⟩, ⟨areaIndex (0,3,4),false,(67559/100000)⟩,
   ⟨areaIndex (2,4,5),true,(91097/250000)⟩, ⟨areaIndex (2,3,8),true,(56911/200000)⟩, ⟨areaIndex (1,2,3),true,(1397/5000)⟩,
   ⟨areaIndex (0,1,9),true,(172313/500000)⟩, ⟨areaIndex (3,7,8),true,(19711/200000)⟩, ⟨areaIndex (0,1,7),true,(79313/500000)⟩,
   ⟨areaIndex (2,5,8),true,(1161/8000)⟩, ⟨areaIndex (0,3,5),true,(107627/1000000)⟩, ⟨areaIndex (0,2,5),true,(19109/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(682229/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(158903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[301, 6, 344, 26, 12, 322],⟨areaIndex (3,5,8),true,(26713/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[34, 10, 339, 345, 343, 313, 17],⟨areaIndex (4,5,8),true,(31567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[34, 307, 340, 343, 24, 312, 310],⟨areaIndex (3,8,9),true,(60341/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[300, 320, 330, 28, 299, 6],⟨areaIndex (2,8,9),false,(5391/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 32, 322, 325, 356, 27],⟨areaIndex (0,2,7),true,(78619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 33, 323, 326, 306, 351],⟨areaIndex (0,3,7),false,(612917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 34, 324, 327, 306, 10],⟨areaIndex (0,4,7),false,(717843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 35, 325, 328, 14, 27],⟨areaIndex (1,2,7),true,(93407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 36, 326, 329, 269, 320],⟨areaIndex (3,5,7),false,(627977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 37, 327, 330, 10, 269],⟨areaIndex (4,5,7),false,(527361/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(527361/1000000)⟩, ⟨areaIndex (3,5,7),false,(627977/1000000)⟩, ⟨areaIndex (1,2,7),true,(93407/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(717843/1000000)⟩, ⟨areaIndex (0,3,7),false,(612917/1000000)⟩, ⟨areaIndex (0,2,7),true,(78619/500000)⟩,
   ⟨areaIndex (2,8,9),false,(5391/10000)⟩, ⟨areaIndex (3,8,9),true,(60341/500000)⟩, ⟨areaIndex (4,5,8),true,(31567/250000)⟩,
   ⟨areaIndex (3,5,8),true,(26713/250000)⟩, ⟨areaIndex (2,3,4),false,(158903/250000)⟩, ⟨areaIndex (2,4,5),false,(682229/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 313, 324, 325, 29, 321, 320],⟨areaIndex (3,4,7),true,(5271/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 315, 20, 10, 363, 24, 6],⟨areaIndex (0,2,8),true,(19467/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 316, 317, 10, 32, 14, 4],⟨areaIndex (1,2,8),true,(173043/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 354, 330],⟨areaIndex (0,2,4),true,(38067/100000)⟩⟩,
   .regular ⟨.polynomial 32,[358, 350, 11],⟨areaIndex (0,3,9),true,(153341/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 345, 336],⟨areaIndex (1,2,3),true,(279407/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 343, 333],⟨areaIndex (1,2,4),true,(359043/1000000)⟩⟩, .regular ⟨.polynomial 34,[338, 335, 6],⟨areaIndex (2,3,4),true,(12711/40000)⟩⟩,
   .regular ⟨.polynomial 35,[335, 29, 16],⟨areaIndex (2,4,5),true,(364393/1000000)⟩⟩, .regular ⟨.polynomial 40,[18, 28, 323],⟨areaIndex (3,5,7),true,(298407/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 325, 324],⟨areaIndex (4,5,7),true,(78067/250000)⟩⟩, .regular ⟨.polynomial 42,[5, 339, 4, 342, 21],⟨areaIndex (1,2,7),true,(18683/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(18683/200000)⟩, ⟨areaIndex (4,5,7),true,(78067/250000)⟩, ⟨areaIndex (3,5,7),true,(298407/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(364393/1000000)⟩, ⟨areaIndex (2,3,4),true,(12711/40000)⟩, ⟨areaIndex (1,2,4),true,(359043/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(279407/1000000)⟩, ⟨areaIndex (0,3,9),true,(153341/500000)⟩, ⟨areaIndex (0,2,4),true,(38067/100000)⟩,
   ⟨areaIndex (1,2,8),true,(173043/1000000)⟩, ⟨areaIndex (0,2,8),true,(19467/100000)⟩, ⟨areaIndex (3,4,7),true,(5271/40000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 7,[344, 340, 343, 3, 22],⟨areaIndex (2,5,7),true,(154859/1000000)⟩⟩, .regular ⟨.polynomial 41,[377, 345, 35, 25, 318],⟨areaIndex (0,2,5),true,(1493/15625)⟩⟩,
   .regular ⟨.polynomial 37,[0, 336, 366, 346, 25],⟨areaIndex (0,3,5),true,(10763/100000)⟩⟩, .regular ⟨.polynomial 11,[2, 369, 329, 377, 340, 0, 19],⟨areaIndex (2,5,8),true,(145131/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[351, 12, 363, 9, 34, 344, 29],⟨areaIndex (0,1,7),true,(31731/200000)⟩⟩, .regular ⟨.polynomial 38,[7, 344, 331, 9, 26, 345, 28],⟨areaIndex (3,7,8),true,(49281/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 365, 353],⟨areaIndex (0,1,9),true,(68931/200000)⟩⟩, .regular ⟨.polynomial 43,[7, 359, 350],⟨areaIndex (1,2,3),true,(55883/200000)⟩⟩,
   .regular ⟨.polynomial 39,[351, 345, 2],⟨areaIndex (2,3,8),true,(142281/500000)⟩⟩, .regular ⟨.polynomial 21,[348, 5, 29],⟨areaIndex (2,4,5),true,(364399/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (2,4,9),false,(635601/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(55883/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(55883/200000)⟩, ⟨areaIndex (2,4,9),false,(635601/1000000)⟩, ⟨areaIndex (2,4,5),true,(364399/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(142281/500000)⟩, ⟨areaIndex (1,2,3),true,(55883/200000)⟩, ⟨areaIndex (0,1,9),true,(68931/200000)⟩,
   ⟨areaIndex (3,7,8),true,(49281/500000)⟩, ⟨areaIndex (0,1,7),true,(31731/200000)⟩, ⟨areaIndex (2,5,8),true,(145131/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(10763/100000)⟩, ⟨areaIndex (0,2,5),true,(1493/15625)⟩, ⟨areaIndex (2,5,7),true,(154859/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 28,[16],⟨areaIndex (2,4,5),false,(27289/40000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(635601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[337, 5, 380, 24, 11, 358],⟨areaIndex (3,5,8),true,(53427/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[31, 9, 375, 381, 379, 349, 16],⟨areaIndex (4,5,8),true,(12627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[31, 343, 376, 379, 23, 348, 346],⟨areaIndex (3,8,9),true,(120683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[336, 356, 366, 26, 335, 6],⟨areaIndex (2,8,9),false,(539091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 29, 358, 361, 392, 26],⟨areaIndex (0,2,7),true,(157243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 30, 359, 362, 342, 387],⟨areaIndex (0,3,7),false,(38307/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[6, 31, 360, 363, 12, 25],⟨areaIndex (1,2,7),true,(46709/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 32, 361, 364, 365, 11],⟨areaIndex (2,5,7),true,(154863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 33, 362, 365, 305, 356],⟨areaIndex (3,5,7),false,(156993/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 34, 363, 366, 10, 305],⟨areaIndex (4,5,7),false,(105471/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(105471/200000)⟩, ⟨areaIndex (3,5,7),false,(156993/250000)⟩, ⟨areaIndex (2,5,7),true,(154863/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(46709/500000)⟩, ⟨areaIndex (0,3,7),false,(38307/62500)⟩, ⟨areaIndex (0,2,7),true,(157243/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(539091/1000000)⟩, ⟨areaIndex (3,8,9),true,(120683/1000000)⟩, ⟨areaIndex (4,5,8),true,(12627/100000)⟩,
   ⟨areaIndex (3,5,8),true,(53427/500000)⟩, ⟨areaIndex (2,3,4),false,(635601/1000000)⟩, ⟨areaIndex (2,4,5),false,(27289/40000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 349, 360, 361, 28, 357, 356],⟨areaIndex (3,4,7),true,(2059/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 351, 19, 10, 399, 23, 6],⟨areaIndex (0,2,8),true,(48669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 352, 353, 10, 31, 14, 5],⟨areaIndex (1,2,8),true,(86531/500000)⟩⟩, .regular ⟨.polynomial 31,[1, 390, 366],⟨areaIndex (0,2,4),true,(95169/250000)⟩⟩,
   .regular ⟨.polynomial 32,[394, 386, 11],⟨areaIndex (0,3,9),true,(306683/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 381, 372],⟨areaIndex (1,2,3),true,(139709/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 379, 369],⟨areaIndex (1,2,4),true,(179531/500000)⟩⟩, .regular ⟨.polynomial 34,[374, 371, 6],⟨areaIndex (2,3,4),true,(19861/62500)⟩⟩,
   .regular ⟨.polynomial 40,[17, 26, 358],⟨areaIndex (3,5,7),true,(18651/62500)⟩⟩, .regular ⟨.polynomial 42,[3, 373, 2, 376, 19],⟨areaIndex (1,2,7),true,(93421/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 400, 360, 408, 371, 31, 14],⟨areaIndex (2,5,8),true,(145133/1000000)⟩⟩, .regular ⟨.polynomial 13,[382, 7, 394, 4, 28, 375, 24],⟨areaIndex (0,1,7),true,(79333/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(79333/500000)⟩, ⟨areaIndex (2,5,8),true,(145133/1000000)⟩, ⟨areaIndex (1,2,7),true,(93421/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(18651/62500)⟩, ⟨areaIndex (2,3,4),true,(19861/62500)⟩, ⟨areaIndex (1,2,4),true,(179531/500000)⟩,
   ⟨areaIndex (1,2,3),true,(139709/500000)⟩, ⟨areaIndex (0,3,9),true,(306683/1000000)⟩, ⟨areaIndex (0,2,4),true,(95169/250000)⟩,
   ⟨areaIndex (1,2,8),true,(86531/500000)⟩, ⟨areaIndex (0,2,8),true,(48669/250000)⟩, ⟨areaIndex (3,4,7),true,(2059/15625)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 38,[3, 375, 362, 4, 21, 376, 23],⟨areaIndex (3,7,8),true,(24641/250000)⟩⟩, .regular ⟨.polynomial 15,[7, 363, 390, 374, 25, 0, 320],⟨areaIndex (1,7,8),true,(3791/31250)⟩⟩,
   .regular ⟨.polynomial 16,[2, 397, 385],⟨areaIndex (0,1,9),true,(172333/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 391, 382],⟨areaIndex (1,2,3),true,(279421/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[389, 2, 367],⟨areaIndex (1,4,7),true,(19207/62500)⟩⟩, .regular ⟨.polynomial 46,[3, 388, 366],⟨areaIndex (1,8,9),true,(19207/62500)⟩⟩,
   .regular ⟨.polynomial 39,[385, 379, 5],⟨areaIndex (2,3,8),true,(71141/250000)⟩⟩, .regular ⟨.polynomial 21,[382, 8, 27],⟨areaIndex (2,4,5),true,(364403/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0],⟨areaIndex (2,3,4),false,(635597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[0, 20, 385, 388, 5, 14],⟨areaIndex (1,2,7),true,(46711/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(46711/500000)⟩, ⟨areaIndex (2,3,4),false,(635597/1000000)⟩, ⟨areaIndex (2,4,5),true,(364403/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(71141/250000)⟩, ⟨areaIndex (1,8,9),true,(19207/62500)⟩, ⟨areaIndex (1,4,7),true,(19207/62500)⟩,
   ⟨areaIndex (1,2,3),true,(279421/1000000)⟩, ⟨areaIndex (0,1,9),true,(172333/500000)⟩, ⟨areaIndex (1,7,8),true,(3791/31250)⟩,
   ⟨areaIndex (3,7,8),true,(24641/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(172333/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(306683/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(179531/500000)⟩,
   ⟨areaIndex (1,2,7),true,(46711/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(19207/62500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(19207/62500)⟩, ⟨areaIndex (2,3,4),true,(19861/62500)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(71141/250000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmStage0
