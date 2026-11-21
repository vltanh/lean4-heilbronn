module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((177901/1000000),(7689/10000)), ((181/1600),(201211/500000)), ((236121/500000),(881577/1000000)), ((61113/100000),(907/1000)), ((181/1600),(203877/250000)), ((61113/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105207/250000),(34213/40000)), ((146849/1000000),(2921/5000)), ((1649/8000),(335049/500000)), ((16553/50000),(192111/250000)), ((6457/8000),(1)), ((15127/125000),(592413/1000000))]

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
   Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(6431371/8000000)⟩, ⟨areaIndex (2,4,9),false,(740503579321/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(175909101953/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(478040747/500000000)⟩, ⟨areaIndex (2,3,4),false,(853477119/1000000000)⟩, ⟨areaIndex (1,5,9),false,(1526226753/1600000000)⟩,
   ⟨areaIndex (1,4,9),false,(1419/1600)⟩, ⟨areaIndex (1,3,5),false,(1583167/1600000)⟩, ⟨areaIndex (1,3,4),false,(1419/1600)⟩,
   ⟨areaIndex (1,2,9),false,(113810238669/250000000000)⟩, ⟨areaIndex (1,2,4),false,(192113/250000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(12281/15625)⟩, ⟨areaIndex (0,2,9),false,(342777713073/500000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,9),false,(1198295853/1600000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(61113/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(296195863/2500000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(181/1600)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (6431371/8000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (740503579321/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (175909101953/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478040747/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (853477119/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (1526226753/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (1419/1600) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1583167/1600000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (1419/1600) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (113810238669/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (192113/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (12281/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (342777713073/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (1198295853/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (61113/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (296195863/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (181/1600) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 2 5 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 9 2 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 1 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 9 0 2 3 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 8 9 0 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,7,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,4,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (0,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 4 3 5 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 4 3 5 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 8 1 2 3 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 9 0 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,7,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (2,3,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (4,5,9) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 8 2 3 4 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 9 2 3 4 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,4,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,2,3,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,2,3) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 8 9 0 1 4 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def terms65 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation66 : Relation := .six 0 3 2 5 7 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,3,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,3,8,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,4,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   clause65_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 61, 35],⟨areaIndex (0,2,8),false,(259323/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 43, 40],⟨areaIndex (4,8,9),false,(4119/8000)⟩⟩,
   .regular ⟨.polynomial 2,[69, 52, 66, 63, 14],⟨areaIndex (0,2,8),true,(14391/125000)⟩⟩, .regular ⟨.polynomial 3,[70, 31, 0, 39, 5],⟨areaIndex (0,2,7),true,(53471/500000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 36, 40, 37, 8],⟨areaIndex (2,5,7),true,(106023/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 40, 66, 42, 19],⟨areaIndex (3,5,8),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 36, 47, 37, 16],⟨areaIndex (4,8,9),true,(58877/500000)⟩⟩, .regular ⟨.polynomial 7,[68, 33, 57, 42, 6],⟨areaIndex (3,8,9),true,(12507/125000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 34, 47, 39, 6],⟨areaIndex (1,2,8),true,(100789/1000000)⟩⟩, .regular ⟨.polynomial 9,[65, 49, 60, 50, 24],⟨areaIndex (4,7,9),true,(120823/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 77, 36, 72, 39, 71, 22],⟨areaIndex (2,5,8),true,(7407/50000)⟩⟩, .regular ⟨.polynomial 11,[49, 62, 43, 71, 47, 67, 24],⟨areaIndex (3,4,7),true,(14193/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(14193/125000)⟩, ⟨areaIndex (2,5,8),true,(7407/50000)⟩, ⟨areaIndex (4,7,9),true,(120823/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(100789/1000000)⟩, ⟨areaIndex (3,8,9),true,(12507/125000)⟩, ⟨areaIndex (4,8,9),true,(58877/500000)⟩,
   ⟨areaIndex (3,5,8),true,(101599/1000000)⟩, ⟨areaIndex (2,5,7),true,(106023/1000000)⟩, ⟨areaIndex (0,2,7),true,(53471/500000)⟩,
   ⟨areaIndex (0,2,8),true,(14391/125000)⟩, ⟨areaIndex (4,8,9),false,(4119/8000)⟩, ⟨areaIndex (0,2,8),false,(259323/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 78, 63, 60, 80, 44, 13],⟨areaIndex (0,1,7),true,(105119/1000000)⟩⟩, .regular ⟨.polynomial 13,[80, 30, 48, 66, 74, 42, 13],⟨areaIndex (0,2,8),true,(28967/200000)⟩⟩,
   .regular ⟨.polynomial 14,[81, 31, 76, 40, 79, 6, 17],⟨areaIndex (0,8,9),true,(52189/500000)⟩⟩, .regular ⟨.polynomial 15,[2, 66, 55],⟨areaIndex (0,1,9),true,(291119/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 12, 52],⟨areaIndex (0,3,7),false,(43169/62500)⟩⟩, .regular ⟨.polynomial 17,[3, 74, 48],⟨areaIndex (0,2,4),true,(66167/200000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 3, 11],⟨areaIndex (0,4,9),true,(78783/250000)⟩⟩, .regular ⟨.polynomial 19,[10, 61, 50],⟨areaIndex (1,2,4),true,(286789/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[56, 52, 8],⟨areaIndex (2,3,4),true,(37443/125000)⟩⟩, .regular ⟨.polynomial 21,[52, 10, 41],⟨areaIndex (2,4,5),true,(16707/50000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 49, 12],⟨areaIndex (2,4,9),true,(306823/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 50, 41],⟨areaIndex (2,5,9),true,(292023/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(292023/1000000)⟩, ⟨areaIndex (2,4,9),true,(306823/1000000)⟩, ⟨areaIndex (2,4,5),true,(16707/50000)⟩,
   ⟨areaIndex (2,3,4),true,(37443/125000)⟩, ⟨areaIndex (1,2,4),true,(286789/1000000)⟩, ⟨areaIndex (0,4,9),true,(78783/250000)⟩,
   ⟨areaIndex (0,2,4),true,(66167/200000)⟩, ⟨areaIndex (0,3,7),false,(43169/62500)⟩, ⟨areaIndex (0,1,9),true,(291119/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(52189/500000)⟩, ⟨areaIndex (0,2,8),true,(28967/200000)⟩, ⟨areaIndex (0,1,7),true,(105119/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[18, 16, 41],⟨areaIndex (3,5,9),true,(58931/200000)⟩⟩, .regular ⟨.polynomial 25,[45, 18, 42],⟨areaIndex (4,5,9),true,(151877/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,9),false,(33293/50000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(693177/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,5,9),false,(348123/500000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (4,5,9),false,(707977/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[79],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 29,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[69],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 30,[11],⟨areaIndex (2,3,4),false,(33293/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[49, 74, 85, 21, 15, 75],⟨areaIndex (4,7,9),true,(12531/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[49, 70, 96, 21, 94, 13, 60],⟨areaIndex (4,5,8),true,(118179/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(118179/1000000)⟩, ⟨areaIndex (4,7,9),true,(12531/100000)⟩, ⟨areaIndex (2,3,4),false,(33293/50000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),false,(707977/1000000)⟩, ⟨areaIndex (2,5,9),false,(348123/500000)⟩, ⟨areaIndex (2,4,5),false,(693177/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(33293/50000)⟩, ⟨areaIndex (4,5,9),true,(151877/500000)⟩, ⟨areaIndex (3,5,9),true,(58931/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[49, 63, 87, 32, 99, 15, 59],⟨areaIndex (3,4,7),true,(4979/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[50, 64, 88, 33, 91, 26, 54],⟨areaIndex (5,7,8),true,(314/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[21, 60, 90, 99, 109, 87, 85],⟨areaIndex (1,2,8),true,(29511/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[49, 70, 81, 0, 48, 12],⟨areaIndex (2,8,9),false,(559787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[50, 71, 82, 1, 81, 17],⟨areaIndex (4,8,9),true,(60561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 4, 73, 77, 108, 23],⟨areaIndex (0,2,7),true,(143137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 5, 74, 78, 56, 105],⟨areaIndex (0,3,7),false,(625307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 6, 75, 79, 80, 21],⟨areaIndex (2,5,7),true,(143599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 7, 76, 80, 12, 69],⟨areaIndex (3,5,7),false,(160163/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 8, 77, 81, 17, 12],⟨areaIndex (4,5,7),false,(271143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[17, 64, 73, 2, 117, 115, 30],⟨areaIndex (0,1,7),true,(133861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 63, 74, 75, 26, 71, 70],⟨areaIndex (3,4,7),true,(63657/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(63657/500000)⟩, ⟨areaIndex (0,1,7),true,(133861/1000000)⟩, ⟨areaIndex (4,5,7),false,(271143/500000)⟩,
   ⟨areaIndex (3,5,7),false,(160163/250000)⟩, ⟨areaIndex (2,5,7),true,(143599/1000000)⟩, ⟨areaIndex (0,3,7),false,(625307/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(143137/1000000)⟩, ⟨areaIndex (4,8,9),true,(60561/500000)⟩, ⟨areaIndex (2,8,9),false,(559787/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(29511/250000)⟩, ⟨areaIndex (5,7,8),true,(314/3125)⟩, ⟨areaIndex (3,4,7),true,(4979/40000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 10, 70, 42, 115, 113, 6],⟨areaIndex (0,2,8),true,(48803/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 11, 68, 13, 29, 18, 96],⟨areaIndex (1,2,8),true,(32161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 12, 69, 14, 73, 25, 71],⟨areaIndex (3,8,9),true,(127583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 68, 10, 15, 109, 106, 102],⟨areaIndex (0,7,8),true,(14679/125000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 80],⟨areaIndex (0,2,3),true,(358641/500000)⟩⟩, .regular ⟨.polynomial 32,[81, 15],⟨areaIndex (2,3,5),true,(70033/100000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 105, 94],⟨areaIndex (0,1,9),true,(319861/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 112, 86],⟨areaIndex (0,2,4),true,(95303/250000)⟩⟩,
   .regular ⟨.polynomial 35,[117, 41, 5],⟨areaIndex (0,3,9),true,(324961/1000000)⟩⟩, .regular ⟨.polynomial 36,[114, 5, 76],⟨areaIndex (0,4,7),true,(37929/125000)⟩⟩,
   .regular ⟨.polynomial 37,[115, 43, 17],⟨areaIndex (0,4,9),true,(637/2000)⟩⟩, .regular ⟨.polynomial 38,[9, 101, 90],⟨areaIndex (1,2,4),true,(69361/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(69361/200000)⟩, ⟨areaIndex (0,4,9),true,(637/2000)⟩, ⟨areaIndex (0,4,7),true,(37929/125000)⟩,
   ⟨areaIndex (0,3,9),true,(324961/1000000)⟩, ⟨areaIndex (0,2,4),true,(95303/250000)⟩, ⟨areaIndex (0,1,9),true,(319861/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(70033/100000)⟩, ⟨areaIndex (0,2,3),true,(358641/500000)⟩, ⟨areaIndex (0,7,8),true,(14679/125000)⟩,
   ⟨areaIndex (3,8,9),true,(127583/1000000)⟩, ⟨areaIndex (1,2,8),true,(32161/200000)⟩, ⟨areaIndex (0,2,8),true,(48803/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[96, 92, 12],⟨areaIndex (2,3,4),true,(156657/500000)⟩⟩, .regular ⟨.polynomial 40,[92, 50, 25],⟨areaIndex (2,4,5),true,(359319/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[94, 89, 27],⟨areaIndex (2,4,9),true,(31131/100000)⟩⟩, .regular ⟨.polynomial 42,[19, 90, 81],⟨areaIndex (2,5,9),true,(329599/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[58, 86, 26],⟨areaIndex (3,5,7),true,(295079/1000000)⟩⟩, .regular ⟨.polynomial 44,[59, 14, 82],⟨areaIndex (3,5,9),true,(161091/500000)⟩⟩,
   .regular ⟨.polynomial 45,[30, 85, 28],⟨areaIndex (4,5,7),true,(311659/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 99, 11, 103, 33],⟨areaIndex (0,2,7),true,(6137/40000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 100, 104, 6, 34],⟨areaIndex (2,5,7),true,(37/250)⟩⟩, .regular ⟨.polynomial 5,[131, 104, 130, 15, 83],⟨areaIndex (3,5,8),true,(5113/50000)⟩⟩,
   .regular ⟨.polynomial 6,[112, 7, 111, 101, 80],⟨areaIndex (4,8,9),true,(24333/200000)⟩⟩, .regular ⟨.polynomial 47,[136, 96, 130, 17, 43],⟨areaIndex (0,3,5),true,(106437/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(106437/1000000)⟩, ⟨areaIndex (4,8,9),true,(24333/200000)⟩, ⟨areaIndex (3,5,8),true,(5113/50000)⟩,
   ⟨areaIndex (2,5,7),true,(37/250)⟩, ⟨areaIndex (0,2,7),true,(6137/40000)⟩, ⟨areaIndex (4,5,7),true,(311659/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(161091/500000)⟩, ⟨areaIndex (3,5,7),true,(295079/1000000)⟩, ⟨areaIndex (2,5,9),true,(329599/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(31131/100000)⟩, ⟨areaIndex (2,4,5),true,(359319/1000000)⟩, ⟨areaIndex (2,3,4),true,(156657/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[13, 112, 123, 113, 87],⟨areaIndex (4,7,9),true,(3929/31250)⟩⟩, .regular ⟨.polynomial 10,[90, 20, 99, 1, 9, 134, 85],⟨areaIndex (2,5,8),true,(161651/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 125, 106, 17, 110, 15, 87],⟨areaIndex (3,4,7),true,(2028/15625)⟩⟩, .regular ⟨.polynomial 12,[115, 19, 126, 15, 20, 107, 48],⟨areaIndex (0,1,7),true,(36589/250000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 107, 38, 15, 6, 108, 48],⟨areaIndex (3,7,8),true,(3949/40000)⟩⟩, .regular ⟨.polynomial 49,[7, 14, 94, 16, 11, 108, 49],⟨areaIndex (3,8,9),true,(65593/500000)⟩⟩,
   .regular ⟨.polynomial 50,[127, 40, 123, 106, 47, 1, 46],⟨areaIndex (1,7,8),true,(123939/1000000)⟩⟩, .regular ⟨.polynomial 51,[25, 130, 7, 106, 144, 100, 93],⟨areaIndex (5,7,9),true,(1468/15625)⟩⟩,
   .regular ⟨.polynomial 14,[27, 97, 8, 106, 145, 2, 48],⟨areaIndex (0,8,9),true,(119739/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 132, 121],⟨areaIndex (0,1,9),true,(83089/250000)⟩⟩,
   .regular ⟨.polynomial 18,[139, 1, 11],⟨areaIndex (0,4,9),true,(83601/250000)⟩⟩, .regular ⟨.polynomial 52,[4, 123, 99],⟨areaIndex (1,8,9),true,(309939/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(309939/1000000)⟩, ⟨areaIndex (0,4,9),true,(83601/250000)⟩, ⟨areaIndex (0,1,9),true,(83089/250000)⟩,
   ⟨areaIndex (0,8,9),true,(119739/1000000)⟩, ⟨areaIndex (5,7,9),true,(1468/15625)⟩, ⟨areaIndex (1,7,8),true,(123939/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(65593/500000)⟩, ⟨areaIndex (3,7,8),true,(3949/40000)⟩, ⟨areaIndex (0,1,7),true,(36589/250000)⟩,
   ⟨areaIndex (3,4,7),true,(2028/15625)⟩, ⟨areaIndex (2,5,8),true,(161651/1000000)⟩, ⟨areaIndex (4,7,9),true,(3929/31250)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[120, 116, 9],⟨areaIndex (2,3,4),true,(19737/62500)⟩⟩, .regular ⟨.polynomial 53,[121, 113, 8],⟨areaIndex (2,3,8),true,(11389/40000)⟩⟩,
   .regular ⟨.polynomial 21,[117, 12, 50],⟨areaIndex (2,4,5),true,(37283/100000)⟩⟩, .regular ⟨.polynomial 22,[119, 114, 14],⟨areaIndex (2,4,9),true,(19483/62500)⟩⟩,
   .regular ⟨.polynomial 23,[19, 115, 8],⟨areaIndex (2,5,9),true,(41869/125000)⟩⟩, .regular ⟨.polynomial 24,[19, 11, 106],⟨areaIndex (3,5,9),true,(163223/500000)⟩⟩,
   .regular ⟨.polynomial 25,[54, 19, 107],⟨areaIndex (4,5,9),true,(83211/250000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,9),false,(62717/100000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (2,5,9),false,(166789/250000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (4,5,9),false,(83131/125000)⟩⟩,
   .regular ⟨.polynomial 29,[40],⟨areaIndex (3,4,5),false,(29967/100000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (2,4,5),false,(42763/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(42763/62500)⟩, ⟨areaIndex (3,4,5),false,(29967/100000)⟩, ⟨areaIndex (4,5,9),false,(83131/125000)⟩,
   ⟨areaIndex (2,5,9),false,(166789/250000)⟩, ⟨areaIndex (2,4,9),false,(62717/100000)⟩, ⟨areaIndex (4,5,9),true,(83211/250000)⟩,
   ⟨areaIndex (3,5,9),true,(163223/500000)⟩, ⟨areaIndex (2,5,9),true,(41869/125000)⟩, ⟨areaIndex (2,4,9),true,(19483/62500)⟩,
   ⟨areaIndex (2,4,5),true,(37283/100000)⟩, ⟨areaIndex (2,3,8),true,(11389/40000)⟩, ⟨areaIndex (2,3,4),true,(19737/62500)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[9],⟨areaIndex (2,3,4),false,(62717/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[112, 137, 148, 21, 14, 138],⟨areaIndex (4,7,9),true,(127703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[112, 12, 159, 49, 26, 44],⟨areaIndex (3,5,8),true,(107153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[112, 126, 150, 31, 153, 25, 116],⟨areaIndex (5,7,8),true,(12789/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[57, 23, 48, 161, 159, 125, 33],⟨areaIndex (4,5,8),true,(1569/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[111, 132, 143, 51, 110, 9],⟨areaIndex (2,8,9),false,(265231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[112, 133, 144, 52, 143, 14],⟨areaIndex (4,8,9),true,(24343/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[111, 127, 145, 146, 172, 31, 162],⟨areaIndex (0,5,8),true,(94409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[110, 1, 20, 146, 115, 7, 138],⟨areaIndex (2,3,8),false,(294059/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 30, 137, 141, 52, 49],⟨areaIndex (0,2,7),true,(16289/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 31, 138, 142, 120, 169],⟨areaIndex (0,3,7),false,(608939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 32, 139, 143, 53, 20],⟨areaIndex (2,5,7),true,(159133/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(159133/1000000)⟩, ⟨areaIndex (0,3,7),false,(608939/1000000)⟩, ⟨areaIndex (0,2,7),true,(16289/100000)⟩,
   ⟨areaIndex (2,3,8),false,(294059/500000)⟩, ⟨areaIndex (0,5,8),true,(94409/1000000)⟩, ⟨areaIndex (4,8,9),true,(24343/200000)⟩,
   ⟨areaIndex (2,8,9),false,(265231/500000)⟩, ⟨areaIndex (4,5,8),true,(1569/12500)⟩, ⟨areaIndex (5,7,8),true,(12789/125000)⟩,
   ⟨areaIndex (3,5,8),true,(107153/1000000)⟩, ⟨areaIndex (4,7,9),true,(127703/1000000)⟩, ⟨areaIndex (2,3,4),false,(62717/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 33, 140, 144, 76, 133],⟨areaIndex (3,5,7),false,(624221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 34, 141, 145, 13, 14],⟨areaIndex (4,5,7),false,(525729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 33, 138, 146, 175, 38, 6],⟨areaIndex (0,5,7),true,(95347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 31, 138, 3, 182, 180, 29],⟨areaIndex (0,1,7),true,(37523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 128, 139, 140, 27, 136, 135],⟨areaIndex (3,4,7),true,(132059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 13, 36, 14, 60, 178, 7],⟨areaIndex (0,2,8),true,(207319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 14, 133, 13, 54, 83, 161],⟨areaIndex (1,2,8),true,(35059/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 15, 134, 14, 138, 25, 136],⟨areaIndex (3,8,9),true,(26859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[22, 133, 13, 15, 58, 5, 167],⟨areaIndex (0,7,8),true,(15357/125000)⟩⟩, .regular ⟨.polynomial 31,[0, 145],⟨areaIndex (0,2,3),true,(361353/500000)⟩⟩,
   .regular ⟨.polynomial 32,[146, 18],⟨areaIndex (2,3,5),true,(351081/500000)⟩⟩, .regular ⟨.polynomial 33,[7, 170, 159],⟨areaIndex (0,1,9),true,(84023/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(84023/250000)⟩, ⟨areaIndex (2,3,5),true,(351081/500000)⟩, ⟨areaIndex (0,2,3),true,(361353/500000)⟩,
   ⟨areaIndex (0,7,8),true,(15357/125000)⟩, ⟨areaIndex (3,8,9),true,(26859/200000)⟩, ⟨areaIndex (1,2,8),true,(35059/200000)⟩,
   ⟨areaIndex (0,2,8),true,(207319/1000000)⟩, ⟨areaIndex (3,4,7),true,(132059/1000000)⟩, ⟨areaIndex (0,1,7),true,(37523/250000)⟩,
   ⟨areaIndex (0,5,7),true,(95347/1000000)⟩, ⟨areaIndex (4,5,7),false,(525729/1000000)⟩, ⟨areaIndex (3,5,7),false,(624221/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[6, 177, 151],⟨areaIndex (0,2,4),true,(393319/1000000)⟩⟩, .regular ⟨.polynomial 37,[178, 40, 18],⟨areaIndex (0,4,9),true,(167227/500000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 164, 153],⟨areaIndex (1,2,4),true,(72259/200000)⟩⟩, .regular ⟨.polynomial 39,[159, 155, 10],⟨areaIndex (2,3,4),true,(318059/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[155, 50, 23],⟨areaIndex (2,4,5),true,(380171/1000000)⟩⟩, .regular ⟨.polynomial 41,[157, 152, 27],⟨areaIndex (2,4,9),true,(313703/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 153, 46],⟨areaIndex (2,5,9),true,(69217/200000)⟩⟩, .regular ⟨.polynomial 43,[28, 50, 27],⟨areaIndex (3,5,7),true,(30819/100000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 12, 145],⟨areaIndex (3,5,9),true,(20903/62500)⟩⟩, .regular ⟨.polynomial 45,[28, 148, 29],⟨areaIndex (4,5,7),true,(5013/15625)⟩⟩,
   .regular ⟨.polynomial 54,[29, 27, 147],⟨areaIndex (4,5,9),true,(68047/200000)⟩⟩, .regular ⟨.polynomial 46,[13, 163, 10, 167, 34],⟨areaIndex (0,2,7),true,(165489/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(165489/1000000)⟩, ⟨areaIndex (4,5,9),true,(68047/200000)⟩, ⟨areaIndex (4,5,7),true,(5013/15625)⟩,
   ⟨areaIndex (3,5,9),true,(20903/62500)⟩, ⟨areaIndex (3,5,7),true,(30819/100000)⟩, ⟨areaIndex (2,5,9),true,(69217/200000)⟩,
   ⟨areaIndex (2,4,9),true,(313703/1000000)⟩, ⟨areaIndex (2,4,5),true,(380171/1000000)⟩, ⟨areaIndex (2,3,4),true,(318059/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(72259/200000)⟩, ⟨areaIndex (0,4,9),true,(167227/500000)⟩, ⟨areaIndex (0,2,4),true,(393319/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 55,[181, 164, 9, 168, 35],⟨areaIndex (1,2,7),true,(47473/500000)⟩⟩, .regular ⟨.polynomial 4,[14, 165, 169, 8, 36],⟨areaIndex (2,5,7),true,(160493/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[62, 48, 195, 15, 148],⟨areaIndex (3,5,8),true,(6709/62500)⟩⟩, .regular ⟨.polynomial 6,[177, 9, 176, 166, 145],⟨areaIndex (4,8,9),true,(60977/500000)⟩⟩,
   .regular ⟨.polynomial 56,[205, 17, 64, 105, 143],⟨areaIndex (0,2,5),true,(96007/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 162, 196, 18, 41],⟨areaIndex (0,3,5),true,(108489/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 178, 189, 179, 153],⟨areaIndex (4,7,9),true,(127709/1000000)⟩⟩, .regular ⟨.polynomial 10,[156, 21, 165, 1, 12, 200, 151],⟨areaIndex (2,5,8),true,(41243/250000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 36, 165, 26, 15, 201, 108],⟨areaIndex (0,4,8),true,(18669/200000)⟩⟩, .regular ⟨.polynomial 12,[181, 20, 192, 18, 21, 173, 49],⟨areaIndex (0,1,7),true,(32347/200000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 173, 42, 18, 7, 174, 46],⟨areaIndex (3,7,8),true,(104041/1000000)⟩⟩, .regular ⟨.polynomial 49,[8, 17, 160, 19, 14, 174, 47],⟨areaIndex (3,8,9),true,(137907/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(137907/1000000)⟩, ⟨areaIndex (3,7,8),true,(104041/1000000)⟩, ⟨areaIndex (0,1,7),true,(32347/200000)⟩,
   ⟨areaIndex (0,4,8),true,(18669/200000)⟩, ⟨areaIndex (2,5,8),true,(41243/250000)⟩, ⟨areaIndex (4,7,9),true,(127709/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(108489/1000000)⟩, ⟨areaIndex (0,2,5),true,(96007/1000000)⟩, ⟨areaIndex (4,8,9),true,(60977/500000)⟩,
   ⟨areaIndex (3,5,8),true,(6709/62500)⟩, ⟨areaIndex (2,5,7),true,(160493/1000000)⟩, ⟨areaIndex (1,2,7),true,(47473/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 58,[20, 64, 176, 15, 180, 13, 51],⟨areaIndex (3,4,7),true,(138839/1000000)⟩⟩, .regular ⟨.polynomial 50,[194, 45, 190, 173, 114, 2, 113],⟨areaIndex (1,7,8),true,(63069/500000)⟩⟩,
   .regular ⟨.polynomial 51,[27, 197, 8, 173, 9, 167, 160],⟨areaIndex (5,7,9),true,(94671/1000000)⟩⟩, .regular ⟨.polynomial 14,[29, 164, 9, 173, 10, 3, 115],⟨areaIndex (0,8,9),true,(15259/125000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 199, 188],⟨areaIndex (0,1,9),true,(69547/200000)⟩⟩, .regular ⟨.polynomial 17,[35, 8, 180],⟨areaIndex (0,2,4),true,(6151/15625)⟩⟩,
   .regular ⟨.polynomial 59,[18, 201, 177],⟨areaIndex (0,2,9),true,(351489/1000000)⟩⟩, .regular ⟨.polynomial 60,[10, 34, 170],⟨areaIndex (0,4,7),true,(309201/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 4, 16],⟨areaIndex (0,4,9),true,(337371/1000000)⟩⟩, .regular ⟨.polynomial 61,[20, 197, 189],⟨areaIndex (1,2,3),true,(140473/500000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 194, 170],⟨areaIndex (1,8,9),true,(156069/500000)⟩⟩, .regular ⟨.polynomial 20,[191, 187, 10],⟨areaIndex (2,3,4),true,(324839/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(324839/1000000)⟩, ⟨areaIndex (1,8,9),true,(156069/500000)⟩, ⟨areaIndex (1,2,3),true,(140473/500000)⟩,
   ⟨areaIndex (0,4,9),true,(337371/1000000)⟩, ⟨areaIndex (0,4,7),true,(309201/1000000)⟩, ⟨areaIndex (0,2,9),true,(351489/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(6151/15625)⟩, ⟨areaIndex (0,1,9),true,(69547/200000)⟩, ⟨areaIndex (0,8,9),true,(15259/125000)⟩,
   ⟨areaIndex (5,7,9),true,(94671/1000000)⟩, ⟨areaIndex (1,7,8),true,(63069/500000)⟩, ⟨areaIndex (3,4,7),true,(138839/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 53,[192, 184, 13],⟨areaIndex (2,3,8),true,(290041/1000000)⟩⟩, .regular ⟨.polynomial 21,[188, 17, 56],⟨areaIndex (2,4,5),true,(95873/250000)⟩⟩,
   .regular ⟨.polynomial 22,[190, 185, 19],⟨areaIndex (2,4,9),true,(313709/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 186, 12],⟨areaIndex (2,5,9),true,(87041/250000)⟩⟩,
   .regular ⟨.polynomial 25,[59, 24, 177],⟨areaIndex (4,5,9),true,(170237/500000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,9),false,(154127/250000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (2,5,9),false,(329763/500000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (4,5,9),false,(162959/250000)⟩⟩,
   .regular ⟨.polynomial 28,[10],⟨areaIndex (1,2,5),true,(140473/500000)⟩⟩, .regular ⟨.polynomial 29,[46],⟨areaIndex (3,4,5),false,(148919/500000)⟩⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (2,4,5),false,(675161/1000000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (2,3,4),false,(154127/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(154127/250000)⟩, ⟨areaIndex (2,4,5),false,(675161/1000000)⟩, ⟨areaIndex (3,4,5),false,(148919/500000)⟩,
   ⟨areaIndex (1,2,5),true,(140473/500000)⟩, ⟨areaIndex (4,5,9),false,(162959/250000)⟩, ⟨areaIndex (2,5,9),false,(329763/500000)⟩,
   ⟨areaIndex (2,4,9),false,(154127/250000)⟩, ⟨areaIndex (4,5,9),true,(170237/500000)⟩, ⟨areaIndex (2,5,9),true,(87041/250000)⟩,
   ⟨areaIndex (2,4,9),true,(313709/1000000)⟩, ⟨areaIndex (2,4,5),true,(95873/250000)⟩, ⟨areaIndex (2,3,8),true,(290041/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[183, 208, 219, 26, 15, 209],⟨areaIndex (4,7,9),true,(128071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[183, 12, 230, 55, 18, 181],⟨areaIndex (0,8,9),false,(205627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[184, 13, 231, 56, 32, 51],⟨areaIndex (3,5,8),true,(13581/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[184, 198, 222, 39, 67, 31, 188],⟨areaIndex (5,7,8),true,(51477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[65, 29, 55, 233, 231, 197, 42],⟨areaIndex (4,5,8),true,(25559/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[183, 204, 215, 58, 214, 14],⟨areaIndex (4,8,9),true,(24391/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[182, 198, 216, 217, 243, 36, 233],⟨areaIndex (0,5,8),true,(2957/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[181, 1, 20, 217, 186, 7, 209],⟨areaIndex (2,3,8),false,(2921/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 31, 208, 212, 58, 26],⟨areaIndex (0,2,7),true,(168403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 32, 209, 213, 191, 240],⟨areaIndex (0,3,7),false,(604067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[10, 33, 210, 214, 24, 55],⟨areaIndex (1,2,7),true,(96881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 34, 211, 215, 60, 21],⟨areaIndex (2,5,7),true,(16377/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(16377/100000)⟩, ⟨areaIndex (1,2,7),true,(96881/1000000)⟩, ⟨areaIndex (0,3,7),false,(604067/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(168403/1000000)⟩, ⟨areaIndex (2,3,8),false,(2921/5000)⟩, ⟨areaIndex (0,5,8),true,(2957/31250)⟩,
   ⟨areaIndex (4,8,9),true,(24391/200000)⟩, ⟨areaIndex (4,5,8),true,(25559/200000)⟩, ⟨areaIndex (5,7,8),true,(51477/500000)⟩,
   ⟨areaIndex (3,5,8),true,(13581/125000)⟩, ⟨areaIndex (0,8,9),false,(205627/500000)⟩, ⟨areaIndex (4,7,9),true,(128071/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 35, 212, 216, 148, 205],⟨areaIndex (3,5,7),false,(61933/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 36, 213, 217, 14, 15],⟨areaIndex (4,5,7),false,(103279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[6, 39, 210, 218, 45, 44, 7],⟨areaIndex (0,5,7),true,(97077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 11, 40, 12, 65, 46, 6],⟨areaIndex (0,2,8),true,(106443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 12, 203, 11, 61, 19, 5],⟨areaIndex (1,2,8),true,(91373/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 202, 11, 12, 33, 2, 236],⟨areaIndex (0,7,8),true,(124609/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 214],⟨areaIndex (0,2,3),true,(724459/1000000)⟩⟩, .regular ⟨.polynomial 32,[215, 15],⟨areaIndex (2,3,5),true,(175701/250000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 47, 219],⟨areaIndex (0,2,4),true,(399231/1000000)⟩⟩, .regular ⟨.polynomial 62,[10, 233, 225],⟨areaIndex (1,2,3),true,(282881/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 232, 221],⟨areaIndex (1,2,4),true,(184373/500000)⟩⟩, .regular ⟨.polynomial 40,[222, 51, 18],⟨areaIndex (2,4,5),true,(385767/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(385767/1000000)⟩, ⟨areaIndex (1,2,4),true,(184373/500000)⟩, ⟨areaIndex (1,2,3),true,(282881/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(399231/1000000)⟩, ⟨areaIndex (2,3,5),true,(175701/250000)⟩, ⟨areaIndex (0,2,3),true,(724459/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(124609/1000000)⟩, ⟨areaIndex (1,2,8),true,(91373/500000)⟩, ⟨areaIndex (0,2,8),true,(106443/500000)⟩,
   ⟨areaIndex (0,5,7),true,(97077/1000000)⟩, ⟨areaIndex (4,5,7),false,(103279/200000)⟩, ⟨areaIndex (3,5,7),false,(61933/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[224, 219, 23],⟨areaIndex (2,4,9),true,(314071/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 220, 46],⟨areaIndex (2,5,9),true,(351441/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 51, 22],⟨areaIndex (3,5,7),true,(315643/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 51, 212],⟨areaIndex (3,5,9),true,(67911/200000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 215, 24],⟨areaIndex (4,5,7),true,(323749/1000000)⟩⟩, .regular ⟨.polynomial 54,[24, 23, 214],⟨areaIndex (4,5,9),true,(1371/4000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 230, 9, 234, 30],⟨areaIndex (0,2,7),true,(42377/250000)⟩⟩, .regular ⟨.polynomial 55,[9, 231, 8, 235, 31],⟨areaIndex (1,2,7),true,(98297/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 232, 236, 8, 32],⟨areaIndex (2,5,7),true,(16421/100000)⟩⟩, .regular ⟨.polynomial 5,[63, 44, 262, 13, 215],⟨areaIndex (3,5,8),true,(21743/200000)⟩⟩,
   .regular ⟨.polynomial 6,[244, 9, 243, 233, 212],⟨areaIndex (4,8,9),true,(121999/1000000)⟩⟩, .regular ⟨.polynomial 56,[272, 15, 65, 38, 210],⟨areaIndex (0,2,5),true,(96859/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(96859/1000000)⟩, ⟨areaIndex (4,8,9),true,(121999/1000000)⟩, ⟨areaIndex (3,5,8),true,(21743/200000)⟩,
   ⟨areaIndex (2,5,7),true,(16421/100000)⟩, ⟨areaIndex (1,2,7),true,(98297/1000000)⟩, ⟨areaIndex (0,2,7),true,(42377/250000)⟩,
   ⟨areaIndex (4,5,9),true,(1371/4000)⟩, ⟨areaIndex (4,5,7),true,(323749/1000000)⟩, ⟨areaIndex (3,5,9),true,(67911/200000)⟩,
   ⟨areaIndex (3,5,7),true,(315643/1000000)⟩, ⟨areaIndex (2,5,9),true,(351441/1000000)⟩, ⟨areaIndex (2,4,9),true,(314071/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[0, 229, 263, 16, 37],⟨areaIndex (0,3,5),true,(110149/1000000)⟩⟩, .regular ⟨.polynomial 10,[222, 18, 231, 0, 11, 266, 217],⟨areaIndex (2,5,8),true,(166403/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[50, 31, 231, 22, 14, 267, 174],⟨areaIndex (0,4,8),true,(11909/125000)⟩⟩, .regular ⟨.polynomial 12,[247, 18, 258, 16, 58, 239, 45],⟨areaIndex (0,1,7),true,(10519/62500)⟩⟩,
   .regular ⟨.polynomial 48,[13, 239, 36, 52, 6, 240, 41],⟨areaIndex (3,7,8),true,(107987/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 16, 226, 53, 13, 240, 42],⟨areaIndex (3,8,9),true,(17761/125000)⟩⟩,
   .regular ⟨.polynomial 58,[54, 63, 242, 14, 246, 12, 47],⟨areaIndex (3,4,7),true,(3571/25000)⟩⟩, .regular ⟨.polynomial 50,[21, 39, 256, 239, 46, 2, 179],⟨areaIndex (1,7,8),true,(128221/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 263, 7, 239, 8, 233, 226],⟨areaIndex (5,7,9),true,(95001/1000000)⟩⟩, .regular ⟨.polynomial 63,[283, 230, 272, 58, 282, 10, 43],⟨areaIndex (1,4,5),true,(30939/250000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 231, 9, 240, 10, 4, 182],⟨areaIndex (0,8,9),true,(123339/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 266, 255],⟨areaIndex (0,1,9),true,(5536/15625)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(5536/15625)⟩, ⟨areaIndex (0,8,9),true,(123339/1000000)⟩, ⟨areaIndex (1,4,5),true,(30939/250000)⟩,
   ⟨areaIndex (5,7,9),true,(95001/1000000)⟩, ⟨areaIndex (1,7,8),true,(128221/1000000)⟩, ⟨areaIndex (3,4,7),true,(3571/25000)⟩,
   ⟨areaIndex (3,8,9),true,(17761/125000)⟩, ⟨areaIndex (3,7,8),true,(107987/1000000)⟩, ⟨areaIndex (0,1,7),true,(10519/62500)⟩,
   ⟨areaIndex (0,4,8),true,(11909/125000)⟩, ⟨areaIndex (2,5,8),true,(166403/1000000)⟩, ⟨areaIndex (0,3,5),true,(110149/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[32, 9, 247],⟨areaIndex (0,2,4),true,(200579/500000)⟩⟩, .regular ⟨.polynomial 59,[18, 268, 244],⟨areaIndex (0,2,9),true,(88877/250000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 32, 237],⟨areaIndex (0,4,7),true,(312881/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 4, 16],⟨areaIndex (0,4,9),true,(34061/100000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 264, 256],⟨areaIndex (1,2,3),true,(284297/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 261, 237],⟨areaIndex (1,8,9),true,(314221/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[258, 254, 11],⟨areaIndex (2,3,4),true,(8221/25000)⟩⟩, .regular ⟨.polynomial 53,[259, 251, 14],⟨areaIndex (2,3,8),true,(293987/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[255, 18, 51],⟨areaIndex (2,4,5),true,(193599/500000)⟩⟩, .regular ⟨.polynomial 23,[24, 252, 12],⟨areaIndex (2,5,9),true,(352211/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[53, 23, 243],⟨areaIndex (4,5,9),true,(171397/500000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,9),false,(306401/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(306401/500000)⟩, ⟨areaIndex (4,5,9),true,(171397/500000)⟩, ⟨areaIndex (2,5,9),true,(352211/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(193599/500000)⟩, ⟨areaIndex (2,3,8),true,(293987/1000000)⟩, ⟨areaIndex (2,3,4),true,(8221/25000)⟩,
   ⟨areaIndex (1,8,9),true,(314221/1000000)⟩, ⟨areaIndex (1,2,3),true,(284297/1000000)⟩, ⟨areaIndex (0,4,9),true,(34061/100000)⟩,
   ⟨areaIndex (0,4,7),true,(312881/1000000)⟩, ⟨areaIndex (0,2,9),true,(88877/250000)⟩, ⟨areaIndex (0,2,4),true,(200579/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 27,[1],⟨areaIndex (2,5,9),false,(328603/500000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (4,5,9),false,(647789/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9],⟨areaIndex (1,2,5),true,(284297/1000000)⟩⟩, .regular ⟨.polynomial 29,[43],⟨areaIndex (3,4,5),false,(74299/250000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (2,4,5),false,(16779/25000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(306401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[249, 274, 285, 26, 14, 275],⟨areaIndex (4,7,9),true,(64237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[249, 11, 296, 51, 17, 247],⟨areaIndex (0,8,9),false,(50919/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[250, 12, 297, 52, 31, 48],⟨areaIndex (3,5,8),true,(6859/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[250, 264, 288, 38, 62, 31, 254],⟨areaIndex (5,7,8),true,(103177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[60, 29, 52, 299, 297, 263, 41],⟨areaIndex (4,5,8),true,(5141/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[247, 263, 281, 282, 308, 34, 298],⟨areaIndex (0,5,8),true,(47399/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(47399/500000)⟩, ⟨areaIndex (4,5,8),true,(5141/40000)⟩, ⟨areaIndex (5,7,8),true,(103177/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(6859/62500)⟩, ⟨areaIndex (0,8,9),false,(50919/125000)⟩, ⟨areaIndex (4,7,9),true,(64237/500000)⟩,
   ⟨areaIndex (2,3,4),false,(306401/500000)⟩, ⟨areaIndex (2,4,5),false,(16779/25000)⟩, ⟨areaIndex (3,4,5),false,(74299/250000)⟩,
   ⟨areaIndex (1,2,5),true,(284297/1000000)⟩, ⟨areaIndex (4,5,9),false,(647789/1000000)⟩, ⟨areaIndex (2,5,9),false,(328603/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[246, 37, 18, 282, 251, 6, 274],⟨areaIndex (2,3,8),false,(116541/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 30, 273, 277, 54, 24],⟨areaIndex (0,2,7),true,(6833/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 31, 274, 278, 256, 305],⟨areaIndex (0,3,7),false,(301167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 32, 275, 279, 22, 52],⟨areaIndex (1,2,7),true,(99107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 33, 276, 280, 56, 19],⟨areaIndex (2,5,7),true,(8271/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 34, 277, 281, 213, 270],⟨areaIndex (3,5,7),false,(617591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 35, 278, 282, 13, 14],⟨areaIndex (4,5,7),false,(10251/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[6, 38, 275, 283, 43, 42, 7],⟨areaIndex (0,5,7),true,(97629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 10, 39, 11, 61, 44, 6],⟨areaIndex (0,2,8),true,(214851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 268, 10, 58, 18, 5],⟨areaIndex (1,2,8),true,(186987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 267, 47, 11, 31, 2, 301],⟨areaIndex (0,7,8),true,(125439/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 279],⟨areaIndex (0,2,3),true,(725289/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(725289/1000000)⟩, ⟨areaIndex (0,7,8),true,(125439/1000000)⟩, ⟨areaIndex (1,2,8),true,(186987/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(214851/1000000)⟩, ⟨areaIndex (0,5,7),true,(97629/1000000)⟩, ⟨areaIndex (4,5,7),false,(10251/20000)⟩,
   ⟨areaIndex (3,5,7),false,(617591/1000000)⟩, ⟨areaIndex (2,5,7),true,(8271/50000)⟩, ⟨areaIndex (1,2,7),true,(99107/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(301167/500000)⟩, ⟨areaIndex (0,2,7),true,(6833/40000)⟩, ⟨areaIndex (2,3,8),false,(116541/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[280, 14],⟨areaIndex (2,3,5),true,(703027/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 46, 284],⟨areaIndex (0,2,4),true,(403123/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 298, 290],⟨areaIndex (1,2,3),true,(285107/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 297, 286],⟨areaIndex (1,2,4),true,(372987/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[287, 50, 17],⟨areaIndex (2,4,5),true,(48491/125000)⟩⟩, .regular ⟨.polynomial 41,[289, 284, 22],⟨areaIndex (2,4,9),true,(157237/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 285, 45],⟨areaIndex (2,5,9),true,(353421/1000000)⟩⟩, .regular ⟨.polynomial 43,[22, 50, 21],⟨areaIndex (3,5,7),true,(80227/250000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 50, 277],⟨areaIndex (3,5,9),true,(5388/15625)⟩⟩, .regular ⟨.polynomial 45,[22, 280, 23],⟨areaIndex (4,5,7),true,(162351/500000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 59, 279],⟨areaIndex (4,5,9),true,(85881/250000)⟩⟩, .regular ⟨.polynomial 64,[332, 304, 47, 49, 268],⟨areaIndex (0,1,4),true,(28407/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(28407/250000)⟩, ⟨areaIndex (4,5,9),true,(85881/250000)⟩, ⟨areaIndex (4,5,7),true,(162351/500000)⟩,
   ⟨areaIndex (3,5,9),true,(5388/15625)⟩, ⟨areaIndex (3,5,7),true,(80227/250000)⟩, ⟨areaIndex (2,5,9),true,(353421/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(157237/500000)⟩, ⟨areaIndex (2,4,5),true,(48491/125000)⟩, ⟨areaIndex (1,2,4),true,(372987/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(285107/1000000)⟩, ⟨areaIndex (0,2,4),true,(403123/1000000)⟩, ⟨areaIndex (2,3,5),true,(703027/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 46,[12, 296, 10, 300, 30],⟨areaIndex (0,2,7),true,(171249/1000000)⟩⟩, .regular ⟨.polynomial 55,[10, 297, 9, 301, 31],⟨areaIndex (1,2,7),true,(99873/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 298, 302, 9, 32],⟨areaIndex (2,5,7),true,(33113/200000)⟩⟩, .regular ⟨.polynomial 5,[62, 43, 328, 14, 281],⟨areaIndex (3,5,8),true,(109767/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[310, 10, 309, 299, 278],⟨areaIndex (4,8,9),true,(1907/15625)⟩⟩, .regular ⟨.polynomial 56,[338, 16, 64, 38, 276],⟨areaIndex (0,2,5),true,(24431/250000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 295, 329, 17, 37],⟨areaIndex (0,3,5),true,(27739/250000)⟩⟩, .regular ⟨.polynomial 10,[288, 19, 297, 0, 12, 332, 283],⟨areaIndex (2,5,8),true,(83511/500000)⟩⟩,
   .regular ⟨.polynomial 57,[49, 32, 297, 23, 15, 333, 240],⟨areaIndex (0,4,8),true,(6011/62500)⟩⟩, .regular ⟨.polynomial 12,[313, 19, 324, 17, 57, 305, 45],⟨areaIndex (0,1,7),true,(171553/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 305, 36, 51, 6, 306, 41],⟨areaIndex (3,7,8),true,(110229/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 17, 292, 52, 14, 306, 42],⟨areaIndex (3,8,9),true,(144779/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(144779/1000000)⟩, ⟨areaIndex (3,7,8),true,(110229/1000000)⟩, ⟨areaIndex (0,1,7),true,(171553/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(6011/62500)⟩, ⟨areaIndex (2,5,8),true,(83511/500000)⟩, ⟨areaIndex (0,3,5),true,(27739/250000)⟩,
   ⟨areaIndex (0,2,5),true,(24431/250000)⟩, ⟨areaIndex (4,8,9),true,(1907/15625)⟩, ⟨areaIndex (3,5,8),true,(109767/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(33113/200000)⟩, ⟨areaIndex (1,2,7),true,(99873/1000000)⟩, ⟨areaIndex (0,2,7),true,(171249/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 58,[53, 63, 308, 15, 312, 13, 47],⟨areaIndex (3,4,7),true,(72471/500000)⟩⟩, .regular ⟨.polynomial 50,[22, 39, 322, 305, 46, 2, 245],⟨areaIndex (1,7,8),true,(64823/500000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 329, 7, 305, 8, 299, 292],⟨areaIndex (5,7,9),true,(95199/1000000)⟩⟩, .regular ⟨.polynomial 63,[15, 296, 338, 57, 348, 10, 43],⟨areaIndex (1,4,5),true,(125543/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 297, 9, 306, 10, 4, 248],⟨areaIndex (0,8,9),true,(62049/500000)⟩⟩, .regular ⟨.polynomial 15,[7, 332, 321],⟨areaIndex (0,1,9),true,(357553/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[33, 9, 313],⟨areaIndex (0,2,4),true,(404027/1000000)⟩⟩, .regular ⟨.polynomial 59,[18, 334, 310],⟨areaIndex (0,2,9),true,(357249/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 33, 303],⟨areaIndex (0,4,7),true,(62923/200000)⟩⟩, .regular ⟨.polynomial 18,[12, 4, 16],⟨areaIndex (0,4,9),true,(171161/500000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 330, 322],⟨areaIndex (1,2,3),true,(285873/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 327, 303],⟨areaIndex (1,8,9),true,(157823/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(157823/500000)⟩, ⟨areaIndex (1,2,3),true,(285873/1000000)⟩, ⟨areaIndex (0,4,9),true,(171161/500000)⟩,
   ⟨areaIndex (0,4,7),true,(62923/200000)⟩, ⟨areaIndex (0,2,9),true,(357249/1000000)⟩, ⟨areaIndex (0,2,4),true,(404027/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(357553/1000000)⟩, ⟨areaIndex (0,8,9),true,(62049/500000)⟩, ⟨areaIndex (1,4,5),true,(125543/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(95199/1000000)⟩, ⟨areaIndex (1,7,8),true,(64823/500000)⟩, ⟨areaIndex (3,4,7),true,(72471/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 20,[324, 320, 11],⟨areaIndex (2,3,4),true,(165471/500000)⟩⟩, .regular ⟨.polynomial 53,[325, 317, 14],⟨areaIndex (2,3,8),true,(296229/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[321, 18, 51],⟨areaIndex (2,4,5),true,(388547/1000000)⟩⟩, .regular ⟨.polynomial 23,[24, 318, 12],⟨areaIndex (2,5,9),true,(88441/250000)⟩⟩,
   .regular ⟨.polynomial 25,[53, 23, 309],⟨areaIndex (4,5,9),true,(343573/1000000)⟩⟩, .regular ⟨.polynomial 65,[29],⟨areaIndex (1,3,4),false,(221593/250000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,9),false,(611453/1000000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,5,9),false,(656427/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (4,5,9),false,(161559/250000)⟩⟩, .regular ⟨.polynomial 28,[10],⟨areaIndex (1,2,5),true,(285873/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[45],⟨areaIndex (3,4,5),false,(296973/1000000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (2,4,5),false,(334529/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(334529/500000)⟩, ⟨areaIndex (3,4,5),false,(296973/1000000)⟩, ⟨areaIndex (1,2,5),true,(285873/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(161559/250000)⟩, ⟨areaIndex (2,5,9),false,(656427/1000000)⟩, ⟨areaIndex (2,4,9),false,(611453/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(221593/250000)⟩, ⟨areaIndex (4,5,9),true,(343573/1000000)⟩, ⟨areaIndex (2,5,9),true,(88441/250000)⟩,
   ⟨areaIndex (2,4,5),true,(388547/1000000)⟩, ⟨areaIndex (2,3,8),true,(296229/1000000)⟩, ⟨areaIndex (2,3,4),true,(165471/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 30,[9],⟨areaIndex (2,3,4),false,(611453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[316, 341, 352, 27, 15, 342],⟨areaIndex (4,7,9),true,(64343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[316, 12, 363, 53, 18, 314],⟨areaIndex (0,8,9),false,(405191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[317, 13, 364, 54, 32, 50],⟨areaIndex (3,5,8),true,(110313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[317, 331, 355, 39, 64, 32, 321],⟨areaIndex (5,7,8),true,(20657/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[62, 30, 54, 366, 364, 330, 43],⟨areaIndex (4,5,8),true,(64387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[12, 330, 348, 349, 375, 35, 365],⟨areaIndex (0,5,8),true,(94883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[313, 38, 19, 349, 318, 6, 341],⟨areaIndex (2,3,8),false,(116419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 31, 340, 344, 56, 25],⟨areaIndex (0,2,7),true,(34353/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 32, 341, 345, 323, 372],⟨areaIndex (0,3,7),false,(601697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 33, 342, 346, 23, 54],⟨areaIndex (1,2,7),true,(10021/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 34, 343, 347, 279, 336],⟨areaIndex (3,5,7),false,(77119/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(77119/125000)⟩, ⟨areaIndex (1,2,7),true,(10021/100000)⟩, ⟨areaIndex (0,3,7),false,(601697/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(34353/200000)⟩, ⟨areaIndex (2,3,8),false,(116419/200000)⟩, ⟨areaIndex (0,5,8),true,(94883/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(64387/500000)⟩, ⟨areaIndex (5,7,8),true,(20657/200000)⟩, ⟨areaIndex (3,5,8),true,(110313/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(405191/1000000)⟩, ⟨areaIndex (4,7,9),true,(64343/500000)⟩, ⟨areaIndex (2,3,4),false,(611453/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 35, 344, 348, 12, 13],⟨areaIndex (4,5,7),false,(31919/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 38, 341, 349, 43, 42, 6],⟨areaIndex (0,5,7),true,(24497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 9, 39, 10, 62, 44, 5],⟨areaIndex (0,2,8),true,(27003/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 10, 334, 9, 59, 17, 4],⟨areaIndex (1,2,8),true,(94593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[19, 333, 47, 10, 31, 2, 367],⟨areaIndex (0,7,8),true,(62917/500000)⟩⟩, .regular ⟨.polynomial 31,[0, 345],⟨areaIndex (0,2,3),true,(181421/250000)⟩⟩,
   .regular ⟨.polynomial 32,[346, 13],⟨areaIndex (2,3,5),true,(140627/200000)⟩⟩, .regular ⟨.polynomial 0,[333, 4, 380],⟨areaIndex (2,3,8),false,(290811/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 47, 351],⟨areaIndex (0,2,4),true,(1013/2500)⟩⟩, .regular ⟨.polynomial 62,[10, 365, 357],⟨areaIndex (1,2,3),true,(28621/100000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 364, 353],⟨areaIndex (1,2,4),true,(187593/500000)⟩⟩, .regular ⟨.polynomial 40,[354, 51, 17],⟨areaIndex (2,4,5),true,(97199/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(97199/250000)⟩, ⟨areaIndex (1,2,4),true,(187593/500000)⟩, ⟨areaIndex (1,2,3),true,(28621/100000)⟩,
   ⟨areaIndex (0,2,4),true,(1013/2500)⟩, ⟨areaIndex (2,3,8),false,(290811/500000)⟩, ⟨areaIndex (2,3,5),true,(140627/200000)⟩,
   ⟨areaIndex (0,2,3),true,(181421/250000)⟩, ⟨areaIndex (0,7,8),true,(62917/500000)⟩, ⟨areaIndex (1,2,8),true,(94593/500000)⟩,
   ⟨areaIndex (0,2,8),true,(27003/125000)⟩, ⟨areaIndex (0,5,7),true,(24497/250000)⟩, ⟨areaIndex (4,5,7),false,(31919/62500)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 41,[356, 351, 22],⟨areaIndex (2,4,9),true,(157343/500000)⟩⟩, .regular ⟨.polynomial 43,[21, 50, 20],⟨areaIndex (3,5,7),true,(323827/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 50, 343],⟨areaIndex (3,5,9),true,(87023/250000)⟩⟩, .regular ⟨.polynomial 45,[21, 346, 22],⟨areaIndex (4,5,7),true,(325059/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 59, 345],⟨areaIndex (4,5,9),true,(171911/500000)⟩⟩, .regular ⟨.polynomial 64,[398, 370, 47, 49, 334],⟨areaIndex (0,1,4),true,(114719/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 362, 9, 366, 29],⟨areaIndex (0,2,7),true,(172003/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 363, 8, 367, 30],⟨areaIndex (1,2,7),true,(25149/250000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 364, 368, 8, 31],⟨areaIndex (2,5,7),true,(166079/1000000)⟩⟩, .regular ⟨.polynomial 5,[62, 43, 394, 14, 347],⟨areaIndex (3,5,8),true,(27581/250000)⟩⟩,
   .regular ⟨.polynomial 6,[376, 9, 375, 365, 344],⟨areaIndex (4,8,9),true,(122073/1000000)⟩⟩, .regular ⟨.polynomial 56,[404, 16, 64, 37, 342],⟨areaIndex (0,2,5),true,(98143/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(98143/1000000)⟩, ⟨areaIndex (4,8,9),true,(122073/1000000)⟩, ⟨areaIndex (3,5,8),true,(27581/250000)⟩,
   ⟨areaIndex (2,5,7),true,(166079/1000000)⟩, ⟨areaIndex (1,2,7),true,(25149/250000)⟩, ⟨areaIndex (0,2,7),true,(172003/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(114719/1000000)⟩, ⟨areaIndex (4,5,9),true,(171911/500000)⟩, ⟨areaIndex (4,5,7),true,(325059/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(87023/250000)⟩, ⟨areaIndex (3,5,7),true,(323827/1000000)⟩, ⟨areaIndex (2,4,9),true,(157343/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 47,[0, 361, 395, 17, 36],⟨areaIndex (0,3,5),true,(55689/500000)⟩⟩, .regular ⟨.polynomial 66,[4, 398, 32, 19, 365, 0, 27],⟨areaIndex (2,5,8),true,(41863/250000)⟩⟩,
   .regular ⟨.polynomial 57,[49, 31, 363, 23, 14, 399, 306],⟨areaIndex (0,4,8),true,(24159/250000)⟩⟩, .regular ⟨.polynomial 12,[379, 18, 390, 16, 57, 371, 44],⟨areaIndex (0,1,7),true,(43269/250000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 371, 35, 51, 6, 372, 40],⟨areaIndex (3,7,8),true,(27859/250000)⟩⟩, .regular ⟨.polynomial 49,[7, 16, 358, 52, 14, 372, 41],⟨areaIndex (3,8,9),true,(36569/250000)⟩⟩,
   .regular ⟨.polynomial 58,[53, 63, 374, 15, 378, 13, 46],⟨areaIndex (3,4,7),true,(73011/500000)⟩⟩, .regular ⟨.polynomial 50,[21, 38, 388, 371, 45, 2, 311],⟨areaIndex (1,7,8),true,(130377/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 395, 7, 371, 8, 365, 358],⟨areaIndex (5,7,9),true,(47649/500000)⟩⟩, .regular ⟨.polynomial 63,[15, 362, 404, 57, 414, 10, 42],⟨areaIndex (1,4,5),true,(31699/250000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 363, 9, 372, 10, 4, 314],⟨areaIndex (0,8,9),true,(124497/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 398, 387],⟨areaIndex (0,1,9),true,(89769/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(89769/250000)⟩, ⟨areaIndex (0,8,9),true,(124497/1000000)⟩, ⟨areaIndex (1,4,5),true,(31699/250000)⟩,
   ⟨areaIndex (5,7,9),true,(47649/500000)⟩, ⟨areaIndex (1,7,8),true,(130377/1000000)⟩, ⟨areaIndex (3,4,7),true,(73011/500000)⟩,
   ⟨areaIndex (3,8,9),true,(36569/250000)⟩, ⟨areaIndex (3,7,8),true,(27859/250000)⟩, ⟨areaIndex (0,1,7),true,(43269/250000)⟩,
   ⟨areaIndex (0,4,8),true,(24159/250000)⟩, ⟨areaIndex (2,5,8),true,(41863/250000)⟩, ⟨areaIndex (0,3,5),true,(55689/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[33, 9, 379],⟨areaIndex (0,2,4),true,(20283/50000)⟩⟩, .regular ⟨.polynomial 59,[18, 400, 376],⟨areaIndex (0,2,9),true,(358003/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 33, 369],⟨areaIndex (0,4,7),true,(31547/100000)⟩⟩, .regular ⟨.polynomial 18,[12, 4, 16],⟨areaIndex (0,4,9),true,(171603/500000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 396, 388],⟨areaIndex (1,2,3),true,(71649/250000)⟩⟩, .regular ⟨.polynomial 52,[9, 393, 369],⟨areaIndex (1,8,9),true,(316377/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[390, 386, 11],⟨areaIndex (2,3,4),true,(166011/500000)⟩⟩, .regular ⟨.polynomial 53,[391, 383, 14],⟨areaIndex (2,3,8),true,(74359/250000)⟩⟩,
   .regular ⟨.polynomial 21,[387, 18, 50],⟨areaIndex (2,4,5),true,(194613/500000)⟩⟩, .regular ⟨.polynomial 23,[24, 384, 12],⟨areaIndex (2,5,9),true,(354377/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[52, 23, 375],⟨areaIndex (4,5,9),true,(343847/1000000)⟩⟩, .regular ⟨.polynomial 65,[29],⟨areaIndex (1,3,4),false,(885281/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(885281/1000000)⟩, ⟨areaIndex (4,5,9),true,(343847/1000000)⟩, ⟨areaIndex (2,5,9),true,(354377/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(194613/500000)⟩, ⟨areaIndex (2,3,8),true,(74359/250000)⟩, ⟨areaIndex (2,3,4),true,(166011/500000)⟩,
   ⟨areaIndex (1,8,9),true,(316377/1000000)⟩, ⟨areaIndex (1,2,3),true,(71649/250000)⟩, ⟨areaIndex (0,4,9),true,(171603/500000)⟩,
   ⟨areaIndex (0,4,7),true,(31547/100000)⟩, ⟨areaIndex (0,2,9),true,(358003/1000000)⟩, ⟨areaIndex (0,2,4),true,(20283/50000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,9),false,(305387/500000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,5,9),false,(656153/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (4,5,9),false,(645623/1000000)⟩⟩, .regular ⟨.polynomial 28,[10],⟨areaIndex (1,2,5),true,(71649/250000)⟩⟩,
   .regular ⟨.polynomial 29,[45],⟨areaIndex (3,4,5),false,(59373/200000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (2,4,5),false,(333989/500000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (2,3,4),false,(305387/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[382, 407, 418, 27, 15, 408],⟨areaIndex (4,7,9),true,(32199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[382, 12, 429, 53, 18, 380],⟨areaIndex (0,8,9),false,(404047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[383, 13, 430, 54, 32, 50],⟨areaIndex (3,5,8),true,(22123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[383, 397, 421, 39, 63, 32, 387],⟨areaIndex (5,7,8),true,(20671/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[61, 30, 54, 432, 430, 396, 43],⟨areaIndex (4,5,8),true,(128867/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(128867/1000000)⟩, ⟨areaIndex (5,7,8),true,(20671/200000)⟩, ⟨areaIndex (3,5,8),true,(22123/200000)⟩,
   ⟨areaIndex (0,8,9),false,(404047/1000000)⟩, ⟨areaIndex (4,7,9),true,(32199/250000)⟩, ⟨areaIndex (2,3,4),false,(305387/500000)⟩,
   ⟨areaIndex (2,4,5),false,(333989/500000)⟩, ⟨areaIndex (3,4,5),false,(59373/200000)⟩, ⟨areaIndex (1,2,5),true,(71649/250000)⟩,
   ⟨areaIndex (4,5,9),false,(645623/1000000)⟩, ⟨areaIndex (2,5,9),false,(656153/1000000)⟩, ⟨areaIndex (2,4,9),false,(305387/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[12, 396, 414, 415, 441, 35, 431],⟨areaIndex (0,5,8),true,(9493/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 30, 405, 409, 55, 24],⟨areaIndex (0,2,7),true,(34453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 31, 406, 410, 388, 437],⟨areaIndex (0,3,7),false,(18793/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 32, 407, 411, 22, 52],⟨areaIndex (1,2,7),true,(50383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 33, 408, 412, 344, 401],⟨areaIndex (3,5,7),false,(61663/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 34, 409, 413, 11, 12],⟨areaIndex (4,5,7),false,(1593/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[58, 37, 406, 414, 42, 41, 5],⟨areaIndex (0,5,7),true,(3927/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 8, 38, 9, 61, 43, 5],⟨areaIndex (0,2,8),true,(216623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 9, 399, 8, 57, 16, 4],⟨areaIndex (1,2,8),true,(190307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 398, 46, 9, 30, 2, 432],⟨areaIndex (0,7,8),true,(15753/125000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 410],⟨areaIndex (0,2,3),true,(362937/500000)⟩⟩, .regular ⟨.polynomial 32,[411, 12],⟨areaIndex (2,3,5),true,(140641/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(140641/200000)⟩, ⟨areaIndex (0,2,3),true,(362937/500000)⟩, ⟨areaIndex (0,7,8),true,(15753/125000)⟩,
   ⟨areaIndex (1,2,8),true,(190307/1000000)⟩, ⟨areaIndex (0,2,8),true,(216623/1000000)⟩, ⟨areaIndex (0,5,7),true,(3927/40000)⟩,
   ⟨areaIndex (4,5,7),false,(1593/3125)⟩, ⟨areaIndex (3,5,7),false,(61663/100000)⟩, ⟨areaIndex (1,2,7),true,(50383/500000)⟩,
   ⟨areaIndex (0,3,7),false,(18793/31250)⟩, ⟨areaIndex (0,2,7),true,(34453/200000)⟩, ⟨areaIndex (0,5,8),true,(9493/100000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 0,[398, 4, 445],⟨areaIndex (2,3,8),false,(581023/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 46, 416],⟨areaIndex (0,2,4),true,(406259/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 430, 422],⟨areaIndex (1,2,3),true,(143383/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 429, 418],⟨areaIndex (1,2,4),true,(376307/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[419, 50, 16],⟨areaIndex (2,4,5),true,(389319/1000000)⟩⟩, .regular ⟨.polynomial 41,[421, 416, 21],⟨areaIndex (2,4,9),true,(78699/250000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 49, 19],⟨areaIndex (3,5,7),true,(162703/500000)⟩⟩, .regular ⟨.polynomial 44,[21, 49, 408],⟨areaIndex (3,5,9),true,(349891/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 411, 21],⟨areaIndex (4,5,7),true,(162611/500000)⟩⟩, .regular ⟨.polynomial 54,[21, 58, 410],⟨areaIndex (4,5,9),true,(17197/50000)⟩⟩,
   .regular ⟨.polynomial 64,[463, 435, 46, 48, 399],⟨areaIndex (0,1,4),true,(115391/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 427, 9, 431, 28],⟨areaIndex (0,2,7),true,(34477/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(34477/200000)⟩, ⟨areaIndex (0,1,4),true,(115391/1000000)⟩, ⟨areaIndex (4,5,9),true,(17197/50000)⟩,
   ⟨areaIndex (4,5,7),true,(162611/500000)⟩, ⟨areaIndex (3,5,9),true,(349891/1000000)⟩, ⟨areaIndex (3,5,7),true,(162703/500000)⟩,
   ⟨areaIndex (2,4,9),true,(78699/250000)⟩, ⟨areaIndex (2,4,5),true,(389319/1000000)⟩, ⟨areaIndex (1,2,4),true,(376307/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(143383/500000)⟩, ⟨areaIndex (0,2,4),true,(406259/1000000)⟩, ⟨areaIndex (2,3,8),false,(581023/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 55,[9, 428, 8, 432, 29],⟨areaIndex (1,2,7),true,(100963/1000000)⟩⟩, .regular ⟨.polynomial 4,[13, 429, 433, 8, 30],⟨areaIndex (2,5,7),true,(83177/500000)⟩⟩,
   .regular ⟨.polynomial 5,[61, 42, 459, 14, 412],⟨areaIndex (3,5,8),true,(55311/500000)⟩⟩, .regular ⟨.polynomial 6,[441, 9, 440, 430, 409],⟨areaIndex (4,8,9),true,(122087/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[469, 16, 63, 36, 407],⟨areaIndex (0,2,5),true,(98353/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 426, 460, 17, 35],⟨areaIndex (0,3,5),true,(111597/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[4, 463, 31, 19, 430, 0, 27],⟨areaIndex (2,5,8),true,(33547/200000)⟩⟩, .regular ⟨.polynomial 57,[48, 30, 428, 23, 14, 464, 371],⟨areaIndex (0,4,8),true,(96881/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[444, 18, 455, 16, 56, 436, 43],⟨areaIndex (0,1,7),true,(173833/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 436, 34, 50, 6, 437, 39],⟨areaIndex (3,7,8),true,(112079/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 16, 423, 51, 14, 437, 40],⟨areaIndex (3,8,9),true,(2298/15625)⟩⟩, .regular ⟨.polynomial 58,[52, 62, 439, 15, 443, 13, 45],⟨areaIndex (3,4,7),true,(73281/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(73281/500000)⟩, ⟨areaIndex (3,8,9),true,(2298/15625)⟩, ⟨areaIndex (3,7,8),true,(112079/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(173833/1000000)⟩, ⟨areaIndex (0,4,8),true,(96881/1000000)⟩, ⟨areaIndex (2,5,8),true,(33547/200000)⟩,
   ⟨areaIndex (0,3,5),true,(111597/1000000)⟩, ⟨areaIndex (0,2,5),true,(98353/1000000)⟩, ⟨areaIndex (4,8,9),true,(122087/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(55311/500000)⟩, ⟨areaIndex (2,5,7),true,(83177/500000)⟩, ⟨areaIndex (1,2,7),true,(100963/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 50,[21, 37, 453, 436, 44, 2, 376],⟨areaIndex (1,7,8),true,(26151/200000)⟩⟩, .regular ⟨.polynomial 51,[25, 460, 7, 436, 8, 430, 423],⟨areaIndex (5,7,9),true,(1907/20000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 427, 469, 56, 479, 10, 41],⟨areaIndex (1,4,5),true,(127481/1000000)⟩⟩, .regular ⟨.polynomial 14,[28, 428, 9, 437, 10, 4, 379],⟨areaIndex (0,8,9),true,(3897/31250)⟩⟩,
   .regular ⟨.polynomial 15,[7, 463, 452],⟨areaIndex (0,1,9),true,(359833/1000000)⟩⟩, .regular ⟨.polynomial 17,[33, 9, 444],⟨areaIndex (0,2,4),true,(50813/125000)⟩⟩,
   .regular ⟨.polynomial 59,[18, 465, 441],⟨areaIndex (0,2,9),true,(71677/200000)⟩⟩, .regular ⟨.polynomial 60,[11, 33, 434],⟨areaIndex (0,4,7),true,(63181/200000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 4, 16],⟨areaIndex (0,4,9),true,(42959/125000)⟩⟩, .regular ⟨.polynomial 61,[20, 461, 453],⟨areaIndex (1,2,3),true,(286963/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 458, 434],⟨areaIndex (1,8,9),true,(63351/200000)⟩⟩, .regular ⟨.polynomial 20,[455, 451, 11],⟨areaIndex (2,3,4),true,(166281/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(166281/500000)⟩, ⟨areaIndex (1,8,9),true,(63351/200000)⟩, ⟨areaIndex (1,2,3),true,(286963/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(42959/125000)⟩, ⟨areaIndex (0,4,7),true,(63181/200000)⟩, ⟨areaIndex (0,2,9),true,(71677/200000)⟩,
   ⟨areaIndex (0,2,4),true,(50813/125000)⟩, ⟨areaIndex (0,1,9),true,(359833/1000000)⟩, ⟨areaIndex (0,8,9),true,(3897/31250)⟩,
   ⟨areaIndex (1,4,5),true,(127481/1000000)⟩, ⟨areaIndex (5,7,9),true,(1907/20000)⟩, ⟨areaIndex (1,7,8),true,(26151/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 53,[456, 448, 14],⟨areaIndex (2,3,8),true,(298079/1000000)⟩⟩, .regular ⟨.polynomial 21,[452, 18, 49],⟨areaIndex (2,4,5),true,(194801/500000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 449, 12],⟨areaIndex (2,5,9),true,(22169/62500)⟩⟩, .regular ⟨.polynomial 25,[51, 23, 440],⟨areaIndex (4,5,9),true,(171977/500000)⟩⟩,
   .regular ⟨.polynomial 65,[29],⟨areaIndex (1,3,4),false,(884609/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,9),false,(305199/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,5,9),false,(328023/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (4,5,9),false,(40331/62500)⟩⟩,
   .regular ⟨.polynomial 28,[10],⟨areaIndex (1,2,5),true,(286963/1000000)⟩⟩, .regular ⟨.polynomial 29,[45],⟨areaIndex (3,4,5),false,(59359/200000)⟩⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (2,4,5),false,(333719/500000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (2,3,4),false,(305199/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(305199/500000)⟩, ⟨areaIndex (2,4,5),false,(333719/500000)⟩, ⟨areaIndex (3,4,5),false,(59359/200000)⟩,
   ⟨areaIndex (1,2,5),true,(286963/1000000)⟩, ⟨areaIndex (4,5,9),false,(40331/62500)⟩, ⟨areaIndex (2,5,9),false,(328023/500000)⟩,
   ⟨areaIndex (2,4,9),false,(305199/500000)⟩, ⟨areaIndex (1,3,4),false,(884609/1000000)⟩, ⟨areaIndex (4,5,9),true,(171977/500000)⟩,
   ⟨areaIndex (2,5,9),true,(22169/62500)⟩, ⟨areaIndex (2,4,5),true,(194801/500000)⟩, ⟨areaIndex (2,3,8),true,(298079/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[447, 472, 483, 27, 15, 473],⟨areaIndex (4,7,9),true,(64427/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[447, 12, 494, 53, 18, 445],⟨areaIndex (0,8,9),false,(5043/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[448, 13, 495, 54, 32, 50],⟨areaIndex (3,5,8),true,(13847/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[448, 462, 486, 39, 62, 32, 452],⟨areaIndex (5,7,8),true,(517/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[61, 30, 54, 497, 495, 461, 43],⟨areaIndex (4,5,8),true,(8057/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[12, 461, 479, 480, 506, 35, 496],⟨areaIndex (0,5,8),true,(18991/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 30, 470, 474, 55, 24],⟨areaIndex (0,2,7),true,(10783/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 31, 471, 475, 453, 502],⟨areaIndex (0,3,7),false,(300599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 32, 472, 476, 22, 52],⟨areaIndex (1,2,7),true,(20211/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 33, 473, 477, 409, 466],⟨areaIndex (3,5,7),false,(616451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 34, 474, 478, 11, 12],⟨areaIndex (4,5,7),false,(509277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[58, 37, 471, 479, 42, 41, 5],⟨areaIndex (0,5,7),true,(49137/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(49137/500000)⟩, ⟨areaIndex (4,5,7),false,(509277/1000000)⟩, ⟨areaIndex (3,5,7),false,(616451/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(20211/200000)⟩, ⟨areaIndex (0,3,7),false,(300599/500000)⟩, ⟨areaIndex (0,2,7),true,(10783/62500)⟩,
   ⟨areaIndex (0,5,8),true,(18991/200000)⟩, ⟨areaIndex (4,5,8),true,(8057/62500)⟩, ⟨areaIndex (5,7,8),true,(517/5000)⟩,
   ⟨areaIndex (3,5,8),true,(13847/125000)⟩, ⟨areaIndex (0,8,9),false,(5043/12500)⟩, ⟨areaIndex (4,7,9),true,(64427/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 8, 38, 9, 61, 43, 5],⟨areaIndex (0,2,8),true,(216939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 9, 464, 8, 57, 16, 4],⟨areaIndex (1,2,8),true,(190889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 463, 46, 9, 30, 2, 497],⟨areaIndex (0,7,8),true,(63061/500000)⟩⟩, .regular ⟨.polynomial 31,[0, 475],⟨areaIndex (0,2,3),true,(181493/250000)⟩⟩,
   .regular ⟨.polynomial 32,[476, 12],⟨areaIndex (2,3,5),true,(2813/4000)⟩⟩, .regular ⟨.polynomial 0,[463, 4, 510],⟨areaIndex (2,3,8),false,(580707/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 46, 481],⟨areaIndex (0,2,4),true,(20341/50000)⟩⟩, .regular ⟨.polynomial 62,[10, 495, 487],⟨areaIndex (1,2,3),true,(57411/200000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 494, 483],⟨areaIndex (1,2,4),true,(376889/1000000)⟩⟩, .regular ⟨.polynomial 40,[484, 50, 16],⟨areaIndex (2,4,5),true,(389647/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[486, 481, 21],⟨areaIndex (2,4,9),true,(157427/500000)⟩⟩, .regular ⟨.polynomial 43,[20, 49, 19],⟨areaIndex (3,5,7),true,(65251/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(65251/200000)⟩, ⟨areaIndex (2,4,9),true,(157427/500000)⟩, ⟨areaIndex (2,4,5),true,(389647/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(376889/1000000)⟩, ⟨areaIndex (1,2,3),true,(57411/200000)⟩, ⟨areaIndex (0,2,4),true,(20341/50000)⟩,
   ⟨areaIndex (2,3,8),false,(580707/1000000)⟩, ⟨areaIndex (2,3,5),true,(2813/4000)⟩, ⟨areaIndex (0,2,3),true,(181493/250000)⟩,
   ⟨areaIndex (0,7,8),true,(63061/500000)⟩, ⟨areaIndex (1,2,8),true,(190889/1000000)⟩, ⟨areaIndex (0,2,8),true,(216939/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 44,[21, 49, 473],⟨areaIndex (3,5,9),true,(5482/15625)⟩⟩, .regular ⟨.polynomial 45,[20, 476, 21],⟨areaIndex (4,5,7),true,(5083/15625)⟩⟩,
   .regular ⟨.polynomial 54,[21, 58, 475],⟨areaIndex (4,5,9),true,(343999/1000000)⟩⟩, .regular ⟨.polynomial 64,[528, 500, 46, 48, 464],⟨areaIndex (0,1,4),true,(463/4000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 492, 9, 496, 28],⟨areaIndex (0,2,7),true,(172591/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 493, 8, 497, 29],⟨areaIndex (1,2,7),true,(50579/500000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 494, 498, 8, 30],⟨areaIndex (2,5,7),true,(166513/1000000)⟩⟩, .regular ⟨.polynomial 5,[61, 42, 524, 14, 477],⟨areaIndex (3,5,8),true,(110781/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[506, 9, 505, 495, 474],⟨areaIndex (4,8,9),true,(61047/500000)⟩⟩, .regular ⟨.polynomial 56,[534, 16, 63, 36, 472],⟨areaIndex (0,2,5),true,(49231/500000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 491, 525, 17, 35],⟨areaIndex (0,3,5),true,(111709/1000000)⟩⟩, .regular ⟨.polynomial 66,[4, 528, 31, 19, 495, 0, 27],⟨areaIndex (2,5,8),true,(83949/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(83949/500000)⟩, ⟨areaIndex (0,3,5),true,(111709/1000000)⟩, ⟨areaIndex (0,2,5),true,(49231/500000)⟩,
   ⟨areaIndex (4,8,9),true,(61047/500000)⟩, ⟨areaIndex (3,5,8),true,(110781/1000000)⟩, ⟨areaIndex (2,5,7),true,(166513/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(50579/500000)⟩, ⟨areaIndex (0,2,7),true,(172591/1000000)⟩, ⟨areaIndex (0,1,4),true,(463/4000)⟩,
   ⟨areaIndex (4,5,9),true,(343999/1000000)⟩, ⟨areaIndex (4,5,7),true,(5083/15625)⟩, ⟨areaIndex (3,5,9),true,(5482/15625)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 57,[48, 30, 493, 23, 14, 529, 436],⟨areaIndex (0,4,8),true,(97013/1000000)⟩⟩, .regular ⟨.polynomial 12,[509, 18, 520, 16, 56, 501, 43],⟨areaIndex (0,1,7),true,(174229/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 501, 34, 50, 6, 502, 39],⟨areaIndex (3,7,8),true,(3513/31250)⟩⟩, .regular ⟨.polynomial 49,[7, 16, 488, 51, 14, 502, 40],⟨areaIndex (3,8,9),true,(36871/250000)⟩⟩,
   .regular ⟨.polynomial 58,[52, 62, 504, 15, 508, 13, 45],⟨areaIndex (3,4,7),true,(29367/200000)⟩⟩, .regular ⟨.polynomial 51,[24, 524, 6, 500, 7, 494, 487],⟨areaIndex (5,7,9),true,(47689/500000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 491, 533, 55, 543, 9, 40],⟨areaIndex (1,4,5),true,(31961/250000)⟩⟩, .regular ⟨.polynomial 14,[27, 492, 8, 501, 9, 3, 443],⟨areaIndex (0,8,9),true,(124811/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 527, 516],⟨areaIndex (0,1,9),true,(360229/1000000)⟩⟩, .regular ⟨.polynomial 17,[32, 8, 508],⟨areaIndex (0,2,4),true,(50869/125000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 31, 497],⟨areaIndex (0,4,7),true,(63227/200000)⟩⟩, .regular ⟨.polynomial 18,[10, 3, 14],⟨areaIndex (0,4,9),true,(171959/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(171959/500000)⟩, ⟨areaIndex (0,4,7),true,(63227/200000)⟩, ⟨areaIndex (0,2,4),true,(50869/125000)⟩,
   ⟨areaIndex (0,1,9),true,(360229/1000000)⟩, ⟨areaIndex (0,8,9),true,(124811/1000000)⟩, ⟨areaIndex (1,4,5),true,(31961/250000)⟩,
   ⟨areaIndex (5,7,9),true,(47689/500000)⟩, ⟨areaIndex (3,4,7),true,(29367/200000)⟩, ⟨areaIndex (3,8,9),true,(36871/250000)⟩,
   ⟨areaIndex (3,7,8),true,(3513/31250)⟩, ⟨areaIndex (0,1,7),true,(174229/1000000)⟩, ⟨areaIndex (0,4,8),true,(97013/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 61,[18, 524, 516],⟨areaIndex (1,2,3),true,(143579/500000)⟩⟩, .regular ⟨.polynomial 20,[517, 513, 8],⟨areaIndex (2,3,4),true,(66567/200000)⟩⟩,
   .regular ⟨.polynomial 53,[518, 510, 11],⟨areaIndex (2,3,8),true,(18651/62500)⟩⟩, .regular ⟨.polynomial 21,[514, 15, 46],⟨areaIndex (2,4,5),true,(38981/100000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 511, 10],⟨areaIndex (2,5,9),true,(354891/1000000)⟩⟩, .regular ⟨.polynomial 25,[48, 20, 502],⟨areaIndex (4,5,9),true,(172003/500000)⟩⟩,
   .regular ⟨.polynomial 65,[26],⟨areaIndex (1,3,4),false,(3537/4000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,9),false,(61019/100000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,5,9),false,(327997/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (4,5,9),false,(645109/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9],⟨areaIndex (1,2,5),true,(143579/500000)⟩⟩, .regular ⟨.polynomial 29,[42],⟨areaIndex (3,4,5),false,(1187/4000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(1187/4000)⟩, ⟨areaIndex (1,2,5),true,(143579/500000)⟩, ⟨areaIndex (4,5,9),false,(645109/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(327997/500000)⟩, ⟨areaIndex (2,4,9),false,(61019/100000)⟩, ⟨areaIndex (1,3,4),false,(3537/4000)⟩,
   ⟨areaIndex (4,5,9),true,(172003/500000)⟩, ⟨areaIndex (2,5,9),true,(354891/1000000)⟩, ⟨areaIndex (2,4,5),true,(38981/100000)⟩,
   ⟨areaIndex (2,3,8),true,(18651/62500)⟩, ⟨areaIndex (2,3,4),true,(66567/200000)⟩, ⟨areaIndex (1,2,3),true,(143579/500000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 30,[10],⟨areaIndex (2,4,5),false,(133433/200000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (2,3,4),false,(61019/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[509, 534, 545, 24, 14, 535],⟨areaIndex (4,7,9),true,(32221/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[509, 12, 556, 50, 28, 46],⟨areaIndex (3,5,8),true,(110861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[509, 523, 547, 35, 58, 28, 513],⟨areaIndex (5,7,8),true,(4137/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[57, 26, 50, 558, 556, 522, 39],⟨areaIndex (4,5,8),true,(16117/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[11, 522, 540, 541, 567, 31, 557],⟨areaIndex (0,5,8),true,(94967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 26, 531, 535, 51, 21],⟨areaIndex (0,2,7),true,(17267/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[6, 27, 532, 536, 514, 563],⟨areaIndex (0,3,7),false,(601099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 28, 533, 537, 20, 48],⟨areaIndex (1,2,7),true,(12651/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 29, 534, 538, 470, 527],⟨areaIndex (3,5,7),false,(19261/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 30, 535, 539, 10, 11],⟨areaIndex (4,5,7),false,(254513/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(254513/500000)⟩, ⟨areaIndex (3,5,7),false,(19261/31250)⟩, ⟨areaIndex (1,2,7),true,(12651/125000)⟩,
   ⟨areaIndex (0,3,7),false,(601099/1000000)⟩, ⟨areaIndex (0,2,7),true,(17267/100000)⟩, ⟨areaIndex (0,5,8),true,(94967/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(16117/125000)⟩, ⟨areaIndex (5,7,8),true,(4137/40000)⟩, ⟨areaIndex (3,5,8),true,(110861/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(32221/250000)⟩, ⟨areaIndex (2,3,4),false,(61019/100000)⟩, ⟨areaIndex (2,4,5),false,(133433/200000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[54, 33, 532, 540, 38, 37, 5],⟨areaIndex (0,5,7),true,(24581/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 8, 34, 9, 57, 39, 5],⟨areaIndex (0,2,8),true,(108553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 9, 525, 8, 53, 15, 4],⟨areaIndex (1,2,8),true,(95597/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 524, 42, 9, 28, 2, 558],⟨areaIndex (0,7,8),true,(5047/40000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 536],⟨areaIndex (0,2,3),true,(29041/40000)⟩⟩, .regular ⟨.polynomial 32,[537, 12],⟨areaIndex (2,3,5),true,(28131/40000)⟩⟩,
   .regular ⟨.polynomial 0,[524, 4, 571],⟨areaIndex (2,3,8),false,(29027/50000)⟩⟩, .regular ⟨.polynomial 34,[5, 42, 542],⟨areaIndex (0,2,4),true,(407119/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 556, 548],⟨areaIndex (1,2,3),true,(35901/125000)⟩⟩, .regular ⟨.polynomial 38,[6, 555, 544],⟨areaIndex (1,2,4),true,(188597/500000)⟩⟩,
   .regular ⟨.polynomial 40,[545, 46, 16],⟨areaIndex (2,4,5),true,(194917/500000)⟩⟩, .regular ⟨.polynomial 41,[547, 542, 20],⟨areaIndex (2,4,9),true,(78721/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(78721/250000)⟩, ⟨areaIndex (2,4,5),true,(194917/500000)⟩, ⟨areaIndex (1,2,4),true,(188597/500000)⟩,
   ⟨areaIndex (1,2,3),true,(35901/125000)⟩, ⟨areaIndex (0,2,4),true,(407119/1000000)⟩, ⟨areaIndex (2,3,8),false,(29027/50000)⟩,
   ⟨areaIndex (2,3,5),true,(28131/40000)⟩, ⟨areaIndex (0,2,3),true,(29041/40000)⟩, ⟨areaIndex (0,7,8),true,(5047/40000)⟩,
   ⟨areaIndex (1,2,8),true,(95597/500000)⟩, ⟨areaIndex (0,2,8),true,(108553/500000)⟩, ⟨areaIndex (0,5,7),true,(24581/250000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 43,[20, 45, 19],⟨areaIndex (3,5,7),true,(163351/500000)⟩⟩, .regular ⟨.polynomial 44,[21, 45, 534],⟨areaIndex (3,5,9),true,(70269/200000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 537, 21],⟨areaIndex (4,5,7),true,(325361/1000000)⟩⟩, .regular ⟨.polynomial 54,[21, 54, 536],⟨areaIndex (4,5,9),true,(34403/100000)⟩⟩,
   .regular ⟨.polynomial 64,[589, 561, 43, 45, 525],⟨areaIndex (0,1,4),true,(5797/50000)⟩⟩, .regular ⟨.polynomial 46,[12, 553, 9, 557, 27],⟨areaIndex (0,2,7),true,(5397/31250)⟩⟩,
   .regular ⟨.polynomial 55,[9, 554, 8, 558, 28],⟨areaIndex (1,2,7),true,(50631/500000)⟩⟩, .regular ⟨.polynomial 4,[13, 555, 559, 8, 29],⟨areaIndex (2,5,7),true,(83301/500000)⟩⟩,
   .regular ⟨.polynomial 5,[57, 41, 585, 14, 538],⟨areaIndex (3,5,8),true,(110863/1000000)⟩⟩, .regular ⟨.polynomial 6,[567, 9, 566, 556, 535],⟨areaIndex (4,8,9),true,(122097/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[595, 16, 59, 35, 533],⟨areaIndex (0,2,5),true,(98519/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 552, 586, 17, 34],⟨areaIndex (0,3,5),true,(55883/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(55883/500000)⟩, ⟨areaIndex (0,2,5),true,(98519/1000000)⟩, ⟨areaIndex (4,8,9),true,(122097/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(110863/1000000)⟩, ⟨areaIndex (2,5,7),true,(83301/500000)⟩, ⟨areaIndex (1,2,7),true,(50631/500000)⟩,
   ⟨areaIndex (0,2,7),true,(5397/31250)⟩, ⟨areaIndex (0,1,4),true,(5797/50000)⟩, ⟨areaIndex (4,5,9),true,(34403/100000)⟩,
   ⟨areaIndex (4,5,7),true,(325361/1000000)⟩, ⟨areaIndex (3,5,9),true,(70269/200000)⟩, ⟨areaIndex (3,5,7),true,(163351/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 66,[4, 589, 31, 19, 556, 0, 27],⟨areaIndex (2,5,8),true,(167987/1000000)⟩⟩, .regular ⟨.polynomial 57,[47, 30, 554, 23, 14, 590, 497],⟨areaIndex (0,4,8),true,(48541/500000)⟩⟩,
   .regular ⟨.polynomial 12,[570, 18, 581, 16, 53, 562, 42],⟨areaIndex (0,1,7),true,(174441/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 562, 34, 49, 6, 563, 38],⟨areaIndex (3,7,8),true,(112591/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 16, 549, 50, 14, 563, 39],⟨areaIndex (3,8,9),true,(9231/62500)⟩⟩, .regular ⟨.polynomial 58,[51, 59, 565, 15, 569, 13, 44],⟨areaIndex (3,4,7),true,(5879/40000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 585, 6, 561, 7, 555, 548],⟨areaIndex (5,7,9),true,(2981/31250)⟩⟩, .regular ⟨.polynomial 14,[26, 552, 7, 561, 8, 2, 503],⟨areaIndex (0,8,9),true,(62433/500000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 587, 576],⟨areaIndex (0,1,9),true,(360441/1000000)⟩⟩, .regular ⟨.polynomial 17,[31, 7, 568],⟨areaIndex (0,2,4),true,(101797/250000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 30, 557],⟨areaIndex (0,4,7),true,(316257/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 3, 13],⟨areaIndex (0,4,9),true,(68809/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(68809/200000)⟩, ⟨areaIndex (0,4,7),true,(316257/1000000)⟩, ⟨areaIndex (0,2,4),true,(101797/250000)⟩,
   ⟨areaIndex (0,1,9),true,(360441/1000000)⟩, ⟨areaIndex (0,8,9),true,(62433/500000)⟩, ⟨areaIndex (5,7,9),true,(2981/31250)⟩,
   ⟨areaIndex (3,4,7),true,(5879/40000)⟩, ⟨areaIndex (3,8,9),true,(9231/62500)⟩, ⟨areaIndex (3,7,8),true,(112591/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(174441/1000000)⟩, ⟨areaIndex (0,4,8),true,(48541/500000)⟩, ⟨areaIndex (2,5,8),true,(167987/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 61,[17, 584, 576],⟨areaIndex (1,2,3),true,(143631/500000)⟩⟩, .regular ⟨.polynomial 20,[577, 573, 7],⟨areaIndex (2,3,4),true,(13319/40000)⟩⟩,
   .regular ⟨.polynomial 53,[578, 570, 10],⟨areaIndex (2,3,8),true,(298591/1000000)⟩⟩, .regular ⟨.polynomial 21,[574, 14, 45],⟨areaIndex (2,4,5),true,(389923/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 571, 9],⟨areaIndex (2,5,9),true,(177497/500000)⟩⟩, .regular ⟨.polynomial 25,[47, 19, 562],⟨areaIndex (4,5,9),true,(344033/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[25],⟨areaIndex (1,3,4),false,(44203/50000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,9),false,(610077/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,5,9),false,(655967/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (4,5,9),false,(322503/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9],⟨areaIndex (1,2,5),true,(143631/500000)⟩⟩, .regular ⟨.polynomial 29,[41],⟨areaIndex (3,4,5),false,(11869/40000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(11869/40000)⟩, ⟨areaIndex (1,2,5),true,(143631/500000)⟩, ⟨areaIndex (4,5,9),false,(322503/500000)⟩,
   ⟨areaIndex (2,5,9),false,(655967/1000000)⟩, ⟨areaIndex (2,4,9),false,(610077/1000000)⟩, ⟨areaIndex (1,3,4),false,(44203/50000)⟩,
   ⟨areaIndex (4,5,9),true,(344033/1000000)⟩, ⟨areaIndex (2,5,9),true,(177497/500000)⟩, ⟨areaIndex (2,4,5),true,(389923/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(298591/1000000)⟩, ⟨areaIndex (2,3,4),true,(13319/40000)⟩, ⟨areaIndex (1,2,3),true,(143631/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 30,[10],⟨areaIndex (2,4,5),false,(26681/40000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (2,3,4),false,(610077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[569, 594, 605, 23, 14, 595],⟨areaIndex (4,7,9),true,(1289/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[569, 12, 616, 49, 27, 45],⟨areaIndex (3,5,8),true,(13863/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[569, 583, 607, 34, 57, 27, 573],⟨areaIndex (5,7,8),true,(103439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[56, 25, 49, 618, 616, 582, 38],⟨areaIndex (4,5,8),true,(2579/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[11, 582, 600, 601, 627, 30, 617],⟨areaIndex (0,5,8),true,(47487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 25, 591, 595, 50, 21],⟨areaIndex (0,2,7),true,(86373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[6, 26, 592, 596, 574, 623],⟨areaIndex (0,3,7),false,(300523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 27, 593, 597, 20, 47],⟨areaIndex (1,2,7),true,(101289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 28, 594, 598, 530, 587],⟨areaIndex (3,5,7),false,(308149/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 29, 595, 599, 10, 11],⟨areaIndex (4,5,7),false,(15903/31250)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(15903/31250)⟩, ⟨areaIndex (3,5,7),false,(308149/500000)⟩, ⟨areaIndex (1,2,7),true,(101289/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(300523/500000)⟩, ⟨areaIndex (0,2,7),true,(86373/500000)⟩, ⟨areaIndex (0,5,8),true,(47487/500000)⟩,
   ⟨areaIndex (4,5,8),true,(2579/20000)⟩, ⟨areaIndex (5,7,8),true,(103439/1000000)⟩, ⟨areaIndex (3,5,8),true,(13863/125000)⟩,
   ⟨areaIndex (4,7,9),true,(1289/10000)⟩, ⟨areaIndex (2,3,4),false,(610077/1000000)⟩, ⟨areaIndex (2,4,5),false,(26681/40000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[53, 32, 592, 600, 37, 36, 5],⟨areaIndex (0,5,7),true,(98351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 8, 33, 9, 56, 38, 5],⟨areaIndex (0,2,8),true,(54299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 9, 585, 8, 52, 15, 4],⟨areaIndex (1,2,8),true,(47839/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 584, 41, 9, 28, 2, 618],⟨areaIndex (0,7,8),true,(126203/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 596],⟨areaIndex (0,2,3),true,(726053/1000000)⟩⟩, .regular ⟨.polynomial 32,[597, 12],⟨areaIndex (2,3,5),true,(703289/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 40, 601],⟨areaIndex (0,2,4),true,(203639/500000)⟩⟩, .regular ⟨.polynomial 62,[9, 615, 607],⟨areaIndex (1,2,3),true,(287289/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 614, 603],⟨areaIndex (1,2,4),true,(94339/250000)⟩⟩, .regular ⟨.polynomial 40,[604, 44, 15],⟨areaIndex (2,4,5),true,(389937/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[606, 601, 19],⟨areaIndex (2,4,9),true,(3149/10000)⟩⟩, .regular ⟨.polynomial 43,[19, 43, 18],⟨areaIndex (3,5,7),true,(163467/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(163467/500000)⟩, ⟨areaIndex (2,4,9),true,(3149/10000)⟩, ⟨areaIndex (2,4,5),true,(389937/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(94339/250000)⟩, ⟨areaIndex (1,2,3),true,(287289/1000000)⟩, ⟨areaIndex (0,2,4),true,(203639/500000)⟩,
   ⟨areaIndex (2,3,5),true,(703289/1000000)⟩, ⟨areaIndex (0,2,3),true,(726053/1000000)⟩, ⟨areaIndex (0,7,8),true,(126203/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(47839/250000)⟩, ⟨areaIndex (0,2,8),true,(54299/250000)⟩, ⟨areaIndex (0,5,7),true,(98351/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 44,[20, 43, 593],⟨areaIndex (3,5,9),true,(879/2500)⟩⟩, .regular ⟨.polynomial 54,[19, 51, 594],⟨areaIndex (4,5,9),true,(344047/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 610, 614, 4, 24],⟨areaIndex (2,5,7),true,(166651/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 36, 640, 9, 593],⟨areaIndex (3,5,8),true,(55453/500000)⟩⟩,
   .regular ⟨.polynomial 56,[649, 10, 52, 29, 587],⟨areaIndex (0,2,5),true,(24637/250000)⟩⟩, .regular ⟨.polynomial 47,[0, 606, 640, 11, 28],⟨areaIndex (0,3,5),true,(27949/250000)⟩⟩,
   .regular ⟨.polynomial 66,[3, 643, 25, 13, 610, 0, 21],⟨areaIndex (2,5,8),true,(42009/250000)⟩⟩, .regular ⟨.polynomial 12,[623, 12, 634, 10, 46, 615, 35],⟨areaIndex (0,1,7),true,(87277/500000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 615, 27, 42, 4, 616, 31],⟨areaIndex (3,7,8),true,(56341/500000)⟩⟩, .regular ⟨.polynomial 49,[5, 10, 602, 43, 8, 616, 32],⟨areaIndex (3,8,9),true,(29561/200000)⟩⟩,
   .regular ⟨.polynomial 58,[44, 51, 618, 9, 622, 8, 37],⟨areaIndex (3,4,7),true,(147047/1000000)⟩⟩, .regular ⟨.polynomial 50,[15, 30, 632, 615, 36, 2, 555],⟨areaIndex (1,7,8),true,(65557/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(65557/500000)⟩, ⟨areaIndex (3,4,7),true,(147047/1000000)⟩, ⟨areaIndex (3,8,9),true,(29561/200000)⟩,
   ⟨areaIndex (3,7,8),true,(56341/500000)⟩, ⟨areaIndex (0,1,7),true,(87277/500000)⟩, ⟨areaIndex (2,5,8),true,(42009/250000)⟩,
   ⟨areaIndex (0,3,5),true,(27949/250000)⟩, ⟨areaIndex (0,2,5),true,(24637/250000)⟩, ⟨areaIndex (3,5,8),true,(55453/500000)⟩,
   ⟨areaIndex (2,5,7),true,(166651/1000000)⟩, ⟨areaIndex (4,5,9),true,(344047/1000000)⟩, ⟨areaIndex (3,5,9),true,(879/2500)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 14,[19, 605, 6, 614, 7, 2, 556],⟨areaIndex (0,8,9),true,(24979/200000)⟩⟩, .regular ⟨.polynomial 15,[5, 640, 629],⟨areaIndex (0,1,9),true,(180277/500000)⟩⟩,
   .regular ⟨.polynomial 67,[651, 22, 5],⟨areaIndex (0,3,7),true,(66377/200000)⟩⟩, .regular ⟨.polynomial 68,[652, 2, 5],⟨areaIndex (0,3,9),true,(3657/10000)⟩⟩,
   .regular ⟨.polynomial 69,[634, 4, 611],⟨areaIndex (1,4,7),true,(158557/500000)⟩⟩, .regular ⟨.polynomial 52,[5, 633, 609],⟨areaIndex (1,8,9),true,(158557/500000)⟩⟩,
   .regular ⟨.polynomial 20,[630, 626, 7],⟨areaIndex (2,3,4),true,(333047/1000000)⟩⟩, .regular ⟨.polynomial 53,[631, 623, 10],⟨areaIndex (2,3,8),true,(149341/500000)⟩⟩,
   .regular ⟨.polynomial 21,[627, 13, 38],⟨areaIndex (2,4,5),true,(194993/500000)⟩⟩, .regular ⟨.polynomial 30,[0],⟨areaIndex (2,3,4),false,(305007/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(305007/500000)⟩, ⟨areaIndex (2,4,5),true,(194993/500000)⟩, ⟨areaIndex (2,3,8),true,(149341/500000)⟩,
   ⟨areaIndex (2,3,4),true,(333047/1000000)⟩, ⟨areaIndex (1,8,9),true,(158557/500000)⟩, ⟨areaIndex (1,4,7),true,(158557/500000)⟩,
   ⟨areaIndex (0,3,9),true,(3657/10000)⟩, ⟨areaIndex (0,3,7),true,(66377/200000)⟩, ⟨areaIndex (0,1,9),true,(180277/500000)⟩,
   ⟨areaIndex (0,8,9),true,(24979/200000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(180277/500000)⟩, ⟨areaIndex (0,2,3),true,(726053/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(66377/200000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(3657/10000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(94339/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(158557/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(158557/500000)⟩, ⟨areaIndex (2,3,4),true,(333047/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(305007/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(149341/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmmStage0
