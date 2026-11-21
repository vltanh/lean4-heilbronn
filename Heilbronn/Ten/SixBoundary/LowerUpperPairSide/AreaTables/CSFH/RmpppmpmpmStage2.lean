module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmpmpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmpmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(46777/100000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((14281/40000),(826603/1000000)), ((652093/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((28461/62500),(907/1000)), ((38579/250000),(80333/125000)), ((145709/1000000),(620869/1000000)), ((113247/250000),(17869/20000)), ((71/100),(1)), ((119863/1000000),(584461/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,9),false,(25470092139/40000000000)⟩, ⟨areaIndex (2,4,5),false,(422864419709/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(25663293/40000000)⟩, ⟨areaIndex (1,8,9),false,(99277575521/125000000000)⟩,
   ⟨areaIndex (1,4,5),false,(826603/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(15795210331/20000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(727523884611/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(570642101707/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(437493825719/500000000000)⟩, ⟨areaIndex (0,2,3),false,(85498506571/100000000000)⟩, ⟨areaIndex (0,1,8),false,(54151421989/100000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(72685289011/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(14281/40000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(1459980577/4000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(13582016779/100000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (25470092139/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (422864419709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (25663293/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (99277575521/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (826603/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (15795210331/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (727523884611/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (570642101707/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (437493825719/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (85498506571/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (54151421989/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (72685289011/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (14281/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1459980577/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (13582016779/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 0 2 4 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 2 4 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 3 5 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 1 3 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 0 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 5 1 2 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 8 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,8,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (3,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,5,9) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 3 0 2 5 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 7 2 3 5 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 4 7 1 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 8 0 2 3 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 8 0 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,3,4,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (4,5,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def terms52 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .fan (2,3,4) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 3 4 5 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 4 3 5 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 5 9 2 3 4 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,4,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,4,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 7 8 0 2 4 5

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,4,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,7,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,3,5,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,5,7,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,4,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms69 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hbox hs,
   clause69_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[66, 49, 63, 53, 19],⟨areaIndex (1,2,5),true,(20139/200000)⟩⟩, .regular ⟨.polynomial 1,[67, 38, 63, 52, 15],⟨areaIndex (1,2,4),true,(52477/500000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 30, 51, 42, 5],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 30, 61, 41, 5],⟨areaIndex (0,4,7),true,(151089/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 25, 49, 33, 4],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 5,[47, 26, 41, 34, 5],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 54, 44, 71, 2, 59, 14],⟨areaIndex (0,2,7),true,(46813/500000)⟩⟩, .regular ⟨.polynomial 7,[46, 55, 34, 60, 45, 56, 15],⟨areaIndex (2,5,7),true,(7831/50000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 54, 29, 58, 36, 55, 14],⟨areaIndex (3,8,9),true,(94169/1000000)⟩⟩, .regular ⟨.polynomial 9,[74, 47, 57, 71, 69, 7, 13],⟨areaIndex (0,1,7),true,(108563/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 72, 64, 49, 65, 48, 11],⟨areaIndex (0,5,7),true,(73101/500000)⟩⟩, .regular ⟨.polynomial 11,[60, 49, 41, 9, 59, 50, 15],⟨areaIndex (1,5,7),true,(19799/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(19799/100000)⟩, ⟨areaIndex (0,5,7),true,(73101/500000)⟩, ⟨areaIndex (0,1,7),true,(108563/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(94169/1000000)⟩, ⟨areaIndex (2,5,7),true,(7831/50000)⟩, ⟨areaIndex (0,2,7),true,(46813/500000)⟩,
   ⟨areaIndex (2,5,8),true,(111151/1000000)⟩, ⟨areaIndex (1,5,8),true,(111151/1000000)⟩, ⟨areaIndex (0,4,7),true,(151089/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (1,2,4),true,(52477/500000)⟩, ⟨areaIndex (1,2,5),true,(20139/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[74, 41, 69, 54, 73, 46, 25],⟨areaIndex (2,4,8),true,(4869/40000)⟩⟩, .regular ⟨.polynomial 13,[11, 43, 51, 62, 65, 47, 16],⟨areaIndex (1,4,7),true,(21229/200000)⟩⟩,
   .regular ⟨.polynomial 14,[79, 40, 63, 71, 77, 46, 27],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 75, 63],⟨areaIndex (0,1,3),true,(294563/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 76, 57],⟨areaIndex (0,2,3),true,(139813/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 71, 39],⟨areaIndex (0,5,9),true,(166101/500000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 4, 51],⟨areaIndex (1,3,4),true,(58429/200000)⟩⟩, .regular ⟨.polynomial 19,[4, 14, 45],⟨areaIndex (1,4,5),true,(31679/100000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 55, 42],⟨areaIndex (2,5,9),true,(17131/50000)⟩⟩, .regular ⟨.polynomial 21,[50, 12, 42],⟨areaIndex (3,5,9),true,(280169/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[59],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[48],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (3,5,9),true,(280169/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(17131/50000)⟩, ⟨areaIndex (1,4,5),true,(31679/100000)⟩, ⟨areaIndex (1,3,4),true,(58429/200000)⟩,
   ⟨areaIndex (0,5,9),true,(166101/500000)⟩, ⟨areaIndex (0,2,3),true,(139813/500000)⟩, ⟨areaIndex (0,1,3),true,(294563/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(112639/1000000)⟩, ⟨areaIndex (1,4,7),true,(21229/200000)⟩, ⟨areaIndex (2,4,8),true,(4869/40000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(32869/50000)⟩⟩, .regular ⟨.polynomial 24,[59],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[84],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 26,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[70],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[45, 70, 89, 22, 86, 16, 61],⟨areaIndex (4,7,8),true,(24031/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[42, 56, 86, 87, 96, 28, 29],⟨areaIndex (1,2,8),true,(95511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[43, 57, 87, 88, 15, 12, 80],⟨areaIndex (1,3,8),true,(343823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[44, 58, 88, 89, 22, 18, 20],⟨areaIndex (1,7,8),true,(59097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[45, 59, 89, 90, 93, 66, 63],⟨areaIndex (3,7,8),true,(14597/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[46, 60, 90, 91, 93, 65, 12],⟨areaIndex (3,8,9),true,(70351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[46, 59, 89, 31, 101, 33, 86],⟨areaIndex (1,2,7),true,(94263/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94263/1000000)⟩, ⟨areaIndex (3,8,9),true,(70351/500000)⟩, ⟨areaIndex (3,7,8),true,(14597/125000)⟩,
   ⟨areaIndex (1,7,8),true,(59097/500000)⟩, ⟨areaIndex (1,3,8),true,(343823/1000000)⟩, ⟨areaIndex (1,2,8),true,(95511/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(24031/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(32869/50000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[43, 66, 24, 84, 87, 76, 15],⟨areaIndex (2,7,9),true,(23289/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[43, 63, 32, 22, 1, 75, 29],⟨areaIndex (2,7,8),true,(101811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[43, 58, 82, 5, 19, 70, 69],⟨areaIndex (3,4,7),true,(116319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[43, 0, 77, 80, 105, 23, 103],⟨areaIndex (0,1,7),true,(16053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[44, 1, 78, 81, 39, 89, 20],⟨areaIndex (1,5,7),true,(10901/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[45, 2, 79, 82, 10, 9, 26],⟨areaIndex (1,7,8),true,(133987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[46, 3, 80, 83, 14, 76],⟨areaIndex (3,5,7),false,(630573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[47, 4, 81, 84, 20, 14],⟨areaIndex (4,5,7),false,(556333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[21, 70, 38, 31, 45, 20],⟨areaIndex (2,8,9),false,(615013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[46, 69, 8, 83, 18, 103, 27],⟨areaIndex (0,5,7),true,(28677/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 66, 9, 8, 89, 78, 77],⟨areaIndex (3,4,7),true,(60563/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[21, 68, 12, 76, 54, 44],⟨areaIndex (1,3,8),false,(4657/6250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(4657/6250)⟩, ⟨areaIndex (3,4,7),true,(60563/500000)⟩, ⟨areaIndex (0,5,7),true,(28677/100000)⟩,
   ⟨areaIndex (2,8,9),false,(615013/1000000)⟩, ⟨areaIndex (4,5,7),false,(556333/1000000)⟩, ⟨areaIndex (3,5,7),false,(630573/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(133987/1000000)⟩, ⟨areaIndex (1,5,7),true,(10901/50000)⟩, ⟨areaIndex (0,1,7),true,(16053/125000)⟩,
   ⟨areaIndex (3,4,7),true,(116319/1000000)⟩, ⟨areaIndex (2,7,8),true,(101811/1000000)⟩, ⟨areaIndex (2,7,9),true,(23289/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[22, 69, 13, 77, 22],⟨areaIndex (3,8,9),false,(601137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 72, 19, 75, 107, 3],⟨areaIndex (0,5,8),true,(94577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 73, 20, 76, 48, 49, 14],⟨areaIndex (1,2,8),true,(97161/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 74],⟨areaIndex (1,3,5),true,(733837/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 75],⟨areaIndex (2,3,5),true,(701661/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 113, 101],⟨areaIndex (0,1,3),true,(39303/125000)⟩⟩,
   .regular ⟨.polynomial 30,[111, 4, 80],⟨areaIndex (0,4,5),true,(280577/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 109, 77],⟨areaIndex (0,5,9),true,(47277/100000)⟩⟩,
   .regular ⟨.polynomial 32,[94, 19, 80],⟨areaIndex (2,4,9),true,(60489/200000)⟩⟩, .regular ⟨.polynomial 33,[49, 20, 79],⟨areaIndex (2,5,9),true,(73213/200000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 21, 78],⟨areaIndex (2,8,9),true,(38907/125000)⟩⟩, .regular ⟨.polynomial 35,[88, 25, 82],⟨areaIndex (3,5,7),true,(37847/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(37847/125000)⟩, ⟨areaIndex (2,8,9),true,(38907/125000)⟩, ⟨areaIndex (2,5,9),true,(73213/200000)⟩,
   ⟨areaIndex (2,4,9),true,(60489/200000)⟩, ⟨areaIndex (0,5,9),true,(47277/100000)⟩, ⟨areaIndex (0,4,5),true,(280577/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(39303/125000)⟩, ⟨areaIndex (2,3,5),true,(701661/1000000)⟩, ⟨areaIndex (1,3,5),true,(733837/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(97161/1000000)⟩, ⟨areaIndex (0,5,8),true,(94577/1000000)⟩, ⟨areaIndex (3,8,9),false,(601137/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[89, 25, 81],⟨areaIndex (3,5,9),true,(163351/500000)⟩⟩, .regular ⟨.polynomial 37,[87, 31, 84],⟨areaIndex (4,5,7),true,(70531/250000)⟩⟩,
   .regular ⟨.polynomial 38,[128, 9, 35, 115, 78],⟨areaIndex (1,2,5),true,(10667/100000)⟩⟩, .regular ⟨.polynomial 1,[129, 6, 125, 114, 77],⟨areaIndex (1,2,4),true,(4351/40000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 104, 115, 11, 40],⟨areaIndex (1,2,3),true,(13033/125000)⟩⟩, .regular ⟨.polynomial 40,[0, 5, 113, 12, 72],⟨areaIndex (2,3,7),true,(12223/125000)⟩⟩,
   .regular ⟨.polynomial 3,[128, 4, 11, 104, 43],⟨areaIndex (0,4,7),true,(179011/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 88, 11, 93, 42],⟨areaIndex (0,5,8),true,(6661/62500)⟩⟩,
   .regular ⟨.polynomial 42,[16, 91, 27, 97, 25],⟨areaIndex (1,5,8),true,(4387/31250)⟩⟩, .regular ⟨.polynomial 43,[16, 92, 61, 98, 26],⟨areaIndex (2,5,8),true,(126583/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[43, 118, 62, 16, 24, 5, 77],⟨areaIndex (0,2,7),true,(21227/200000)⟩⟩, .regular ⟨.polynomial 7,[110, 119, 9, 6, 109, 19, 79],⟨areaIndex (2,5,7),true,(82851/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(82851/500000)⟩, ⟨areaIndex (0,2,7),true,(21227/200000)⟩, ⟨areaIndex (2,5,8),true,(126583/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(4387/31250)⟩, ⟨areaIndex (0,5,8),true,(6661/62500)⟩, ⟨areaIndex (0,4,7),true,(179011/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(12223/125000)⟩, ⟨areaIndex (1,2,3),true,(13033/125000)⟩, ⟨areaIndex (1,2,4),true,(4351/40000)⟩,
   ⟨areaIndex (1,2,5),true,(10667/100000)⟩, ⟨areaIndex (4,5,7),true,(70531/250000)⟩, ⟨areaIndex (3,5,9),true,(163351/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[11, 36, 14, 120, 112, 31, 44],⟨areaIndex (1,7,9),true,(93843/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 11, 21, 111, 10, 26, 45],⟨areaIndex (1,4,7),true,(121921/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 100, 22, 131, 137, 106, 87],⟨areaIndex (1,4,8),true,(120591/1000000)⟩⟩, .regular ⟨.polynomial 47,[58, 101, 22, 132, 48, 107, 88],⟨areaIndex (2,4,8),true,(8323/62500)⟩⟩,
   .regular ⟨.polynomial 48,[15, 133, 20, 108, 135, 102, 89],⟨areaIndex (4,8,9),true,(113957/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 137, 11],⟨areaIndex (0,2,3),true,(296919/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[135, 10, 104],⟨areaIndex (0,4,5),true,(9143/31250)⟩⟩, .regular ⟨.polynomial 18,[127, 5, 32],⟨areaIndex (1,3,4),true,(336047/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 11, 106],⟨areaIndex (1,4,5),true,(14159/40000)⟩⟩, .regular ⟨.polynomial 50,[15, 119, 34],⟨areaIndex (2,3,4),true,(31191/100000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 45, 104],⟨areaIndex (2,5,9),true,(375147/1000000)⟩⟩, .regular ⟨.polynomial 51,[109, 6, 104],⟨areaIndex (4,5,9),true,(299957/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(299957/1000000)⟩, ⟨areaIndex (2,5,9),true,(375147/1000000)⟩, ⟨areaIndex (2,3,4),true,(31191/100000)⟩,
   ⟨areaIndex (1,4,5),true,(14159/40000)⟩, ⟨areaIndex (1,3,4),true,(336047/1000000)⟩, ⟨areaIndex (0,4,5),true,(9143/31250)⟩,
   ⟨areaIndex (0,2,3),true,(296919/1000000)⟩, ⟨areaIndex (4,8,9),true,(113957/1000000)⟩, ⟨areaIndex (2,4,8),true,(8323/62500)⟩,
   ⟨areaIndex (1,4,8),true,(120591/1000000)⟩, ⟨areaIndex (1,4,7),true,(121921/1000000)⟩, ⟨areaIndex (1,7,9),true,(93843/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(700043/1000000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (4,5,9),false,(624853/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (0,2,5),true,(9143/31250)⟩⟩, .regular ⟨.polynomial 26,[34],⟨areaIndex (3,4,5),false,(298339/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6],⟨areaIndex (2,4,5),false,(68809/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[105, 23, 149, 18, 146, 13, 121],⟨areaIndex (4,7,8),true,(97369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[102, 116, 22, 147, 36, 10, 38],⟨areaIndex (1,3,8),true,(74241/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[103, 117, 23, 148, 51, 17, 50],⟨areaIndex (1,7,8),true,(33759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[104, 118, 24, 149, 14, 10, 39],⟨areaIndex (2,3,8),true,(350853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[105, 119, 25, 150, 22, 131, 21],⟨areaIndex (2,7,8),true,(25993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[106, 120, 26, 151, 154, 47, 34],⟨areaIndex (3,7,8),true,(3873/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[107, 121, 27, 152, 154, 126, 34],⟨areaIndex (3,8,9),true,(2933/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(2933/20000)⟩, ⟨areaIndex (3,7,8),true,(3873/31250)⟩, ⟨areaIndex (2,7,8),true,(25993/250000)⟩,
   ⟨areaIndex (2,3,8),true,(350853/1000000)⟩, ⟨areaIndex (1,7,8),true,(33759/250000)⟩, ⟨areaIndex (1,3,8),true,(74241/200000)⟩,
   ⟨areaIndex (4,7,8),true,(97369/1000000)⟩, ⟨areaIndex (2,4,5),false,(68809/100000)⟩, ⟨areaIndex (3,4,5),false,(298339/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(9143/31250)⟩, ⟨areaIndex (4,5,9),false,(624853/1000000)⟩, ⟨areaIndex (2,5,9),false,(700043/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[107, 120, 150, 29, 162, 32, 147],⟨areaIndex (1,2,7),true,(47333/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[49, 2, 5, 145, 148, 137, 38],⟨areaIndex (2,7,9),true,(1503/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[103, 118, 25, 6, 18, 130, 129],⟨areaIndex (3,4,7),true,(121459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[103, 0, 137, 33, 36, 47, 18],⟨areaIndex (1,5,7),true,(29409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[104, 1, 138, 34, 49, 9, 25],⟨areaIndex (1,7,8),true,(28091/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[105, 2, 139, 35, 73, 135],⟨areaIndex (3,5,7),false,(155779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[106, 3, 140, 36, 13, 14],⟨areaIndex (4,5,7),false,(263361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[75, 43, 31, 37, 169, 49, 166],⟨areaIndex (0,1,7),true,(33363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[76, 133, 34, 11, 39, 111],⟨areaIndex (1,3,8),false,(369881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 131, 35, 29, 106, 20],⟨areaIndex (2,8,9),false,(118757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[107, 130, 8, 144, 19, 27, 50],⟨areaIndex (0,5,7),true,(318893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 127, 9, 13, 25, 139, 138],⟨areaIndex (3,4,7),true,(63643/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(63643/500000)⟩, ⟨areaIndex (0,5,7),true,(318893/1000000)⟩, ⟨areaIndex (2,8,9),false,(118757/200000)⟩,
   ⟨areaIndex (1,3,8),false,(369881/500000)⟩, ⟨areaIndex (0,1,7),true,(33363/250000)⟩, ⟨areaIndex (4,5,7),false,(263361/500000)⟩,
   ⟨areaIndex (3,5,7),false,(155779/250000)⟩, ⟨areaIndex (1,7,8),true,(28091/200000)⟩, ⟨areaIndex (1,5,7),true,(29409/125000)⟩,
   ⟨areaIndex (3,4,7),true,(121459/1000000)⟩, ⟨areaIndex (2,7,9),true,(1503/12500)⟩, ⟨areaIndex (1,2,7),true,(47333/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 131, 18, 134, 44, 45, 11],⟨areaIndex (1,2,8),true,(6211/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[23, 130, 32, 135, 30, 53],⟨areaIndex (0,5,8),true,(11391/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[24, 131, 33, 136, 111, 25],⟨areaIndex (2,8,9),false,(586433/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 134],⟨areaIndex (1,3,5),true,(148061/200000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 135],⟨areaIndex (2,3,5),true,(351911/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 173, 161],⟨areaIndex (0,1,3),true,(79863/250000)⟩⟩,
   .regular ⟨.polynomial 30,[171, 4, 140],⟨areaIndex (0,4,5),true,(29991/100000)⟩⟩, .regular ⟨.polynomial 31,[8, 169, 137],⟨areaIndex (0,5,9),true,(504893/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[50, 154, 8],⟨areaIndex (2,3,4),true,(31807/100000)⟩⟩, .regular ⟨.polynomial 32,[155, 19, 141],⟨areaIndex (2,4,9),true,(957/3125)⟩⟩,
   .regular ⟨.polynomial 34,[24, 20, 138],⟨areaIndex (2,8,9),true,(79303/250000)⟩⟩, .regular ⟨.polynomial 35,[148, 24, 142],⟨areaIndex (3,5,7),true,(19371/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(19371/62500)⟩, ⟨areaIndex (2,8,9),true,(79303/250000)⟩, ⟨areaIndex (2,4,9),true,(957/3125)⟩,
   ⟨areaIndex (2,3,4),true,(31807/100000)⟩, ⟨areaIndex (0,5,9),true,(504893/1000000)⟩, ⟨areaIndex (0,4,5),true,(29991/100000)⟩,
   ⟨areaIndex (0,1,3),true,(79863/250000)⟩, ⟨areaIndex (2,3,5),true,(351911/500000)⟩, ⟨areaIndex (1,3,5),true,(148061/200000)⟩,
   ⟨areaIndex (2,8,9),false,(586433/1000000)⟩, ⟨areaIndex (0,5,8),true,(11391/100000)⟩, ⟨areaIndex (1,2,8),true,(6211/62500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[149, 24, 141],⟨areaIndex (3,5,9),true,(6653/20000)⟩⟩, .regular ⟨.polynomial 37,[147, 31, 144],⟨areaIndex (4,5,7),true,(283369/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[188, 9, 35, 57, 138],⟨areaIndex (1,2,5),true,(28059/250000)⟩⟩, .regular ⟨.polynomial 1,[189, 5, 185, 174, 137],⟨areaIndex (1,2,4),true,(54697/500000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 164, 175, 11, 39],⟨areaIndex (1,2,3),true,(27103/250000)⟩⟩, .regular ⟨.polynomial 40,[0, 5, 173, 12, 132],⟨areaIndex (2,3,7),true,(100039/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 147, 10, 152, 40],⟨areaIndex (0,5,8),true,(59891/500000)⟩⟩, .regular ⟨.polynomial 42,[15, 150, 27, 156, 25],⟨areaIndex (1,5,8),true,(36401/250000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 151, 56, 157, 26],⟨areaIndex (2,5,8),true,(8111/62500)⟩⟩, .regular ⟨.polynomial 44,[42, 177, 57, 15, 22, 4, 136],⟨areaIndex (0,2,7),true,(57927/500000)⟩⟩,
   .regular ⟨.polynomial 7,[169, 178, 8, 5, 168, 18, 138],⟨areaIndex (2,5,7),true,(168117/1000000)⟩⟩, .regular ⟨.polynomial 54,[9, 171, 153, 14, 47, 5, 103],⟨areaIndex (4,7,9),true,(94753/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(94753/1000000)⟩, ⟨areaIndex (2,5,7),true,(168117/1000000)⟩, ⟨areaIndex (0,2,7),true,(57927/500000)⟩,
   ⟨areaIndex (2,5,8),true,(8111/62500)⟩, ⟨areaIndex (1,5,8),true,(36401/250000)⟩, ⟨areaIndex (0,5,8),true,(59891/500000)⟩,
   ⟨areaIndex (2,3,7),true,(100039/1000000)⟩, ⟨areaIndex (1,2,3),true,(27103/250000)⟩, ⟨areaIndex (1,2,4),true,(54697/500000)⟩,
   ⟨areaIndex (1,2,5),true,(28059/250000)⟩, ⟨areaIndex (4,5,7),true,(283369/1000000)⟩, ⟨areaIndex (3,5,9),true,(6653/20000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 55,[161, 14, 153, 15, 11, 56, 43],⟨areaIndex (3,8,9),true,(74379/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 11, 21, 171, 10, 25, 105],⟨areaIndex (1,4,7),true,(125529/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 160, 22, 191, 197, 166, 147],⟨areaIndex (1,4,8),true,(60903/500000)⟩⟩, .regular ⟨.polynomial 47,[57, 161, 22, 192, 48, 167, 148],⟨areaIndex (2,4,8),true,(68329/500000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 193, 20, 168, 195, 162, 149],⟨areaIndex (4,8,9),true,(117979/1000000)⟩⟩, .regular ⟨.polynomial 56,[20, 159, 175, 16, 11, 53, 52],⟨areaIndex (3,4,7),true,(4041/31250)⟩⟩,
   .regular ⟨.polynomial 16,[8, 198, 12],⟨areaIndex (0,2,3),true,(308893/1000000)⟩⟩, .regular ⟨.polynomial 49,[196, 12, 165],⟨areaIndex (0,4,5),true,(152891/500000)⟩⟩,
   .regular ⟨.polynomial 18,[188, 6, 2],⟨areaIndex (1,3,4),true,(347841/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 13, 167],⟨areaIndex (1,4,5),true,(36041/100000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 180, 4],⟨areaIndex (2,3,4),true,(322351/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 14, 169],⟨areaIndex (2,4,5),true,(179717/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(179717/500000)⟩, ⟨areaIndex (2,3,4),true,(322351/1000000)⟩, ⟨areaIndex (1,4,5),true,(36041/100000)⟩,
   ⟨areaIndex (1,3,4),true,(347841/1000000)⟩, ⟨areaIndex (0,4,5),true,(152891/500000)⟩, ⟨areaIndex (0,2,3),true,(308893/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(4041/31250)⟩, ⟨areaIndex (4,8,9),true,(117979/1000000)⟩, ⟨areaIndex (2,4,8),true,(68329/500000)⟩,
   ⟨areaIndex (1,4,8),true,(60903/500000)⟩, ⟨areaIndex (1,4,7),true,(125529/1000000)⟩, ⟨areaIndex (3,8,9),true,(74379/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[13, 46, 166],⟨areaIndex (2,5,9),true,(381357/1000000)⟩⟩, .regular ⟨.polynomial 21,[174, 12, 166],⟨areaIndex (3,5,9),true,(167379/500000)⟩⟩,
   .regular ⟨.polynomial 51,[172, 9, 167],⟨areaIndex (4,5,9),true,(303979/1000000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(696021/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(618643/1000000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (0,2,5),true,(152891/500000)⟩⟩,
   .regular ⟨.polynomial 26,[37],⟨areaIndex (3,4,5),false,(148089/500000)⟩⟩, .regular ⟨.polynomial 52,[8],⟨areaIndex (2,4,5),false,(677649/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8],⟨areaIndex (2,3,4),false,(320283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[169, 27, 213, 23, 210, 17, 185],⟨areaIndex (4,7,8),true,(24437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[166, 180, 27, 211, 40, 13, 42],⟨areaIndex (1,3,8),true,(94481/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[167, 181, 28, 212, 51, 21, 55],⟨areaIndex (1,7,8),true,(14057/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(14057/100000)⟩, ⟨areaIndex (1,3,8),true,(94481/250000)⟩, ⟨areaIndex (4,7,8),true,(24437/250000)⟩,
   ⟨areaIndex (2,3,4),false,(320283/500000)⟩, ⟨areaIndex (2,4,5),false,(677649/1000000)⟩, ⟨areaIndex (3,4,5),false,(148089/500000)⟩,
   ⟨areaIndex (0,2,5),true,(152891/500000)⟩, ⟨areaIndex (4,5,9),false,(618643/1000000)⟩, ⟨areaIndex (2,5,9),false,(696021/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(303979/1000000)⟩, ⟨areaIndex (3,5,9),true,(167379/500000)⟩, ⟨areaIndex (2,5,9),true,(381357/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[168, 182, 29, 213, 17, 13, 43],⟨areaIndex (2,3,8),true,(45199/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[169, 183, 30, 214, 27, 195, 26],⟨areaIndex (2,7,8),true,(105523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[170, 184, 31, 215, 218, 20, 38],⟨areaIndex (3,7,8),true,(126709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[169, 181, 213, 52, 225, 36, 210],⟨areaIndex (1,2,7),true,(11879/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[55, 1, 4, 208, 211, 200, 41],⟨areaIndex (2,7,9),true,(121187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 23, 199, 35, 38, 49, 19],⟨areaIndex (1,5,7),true,(242179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 24, 200, 36, 53, 7, 27],⟨areaIndex (1,7,8),true,(143319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 25, 201, 37, 135, 197],⟨areaIndex (3,5,7),false,(309573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 26, 202, 38, 12, 13],⟨areaIndex (4,5,7),false,(129109/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[137, 45, 34, 39, 231, 51, 228],⟨areaIndex (0,1,7),true,(67487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[138, 195, 37, 9, 41, 173],⟨areaIndex (1,3,8),false,(735851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[168, 35, 6, 205, 17, 27, 51],⟨areaIndex (0,5,7),true,(167431/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(167431/500000)⟩, ⟨areaIndex (1,3,8),false,(735851/1000000)⟩, ⟨areaIndex (0,1,7),true,(67487/500000)⟩,
   ⟨areaIndex (4,5,7),false,(129109/250000)⟩, ⟨areaIndex (3,5,7),false,(309573/500000)⟩, ⟨areaIndex (1,7,8),true,(143319/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(242179/1000000)⟩, ⟨areaIndex (2,7,9),true,(121187/1000000)⟩, ⟨areaIndex (1,2,7),true,(11879/125000)⟩,
   ⟨areaIndex (3,7,8),true,(126709/1000000)⟩, ⟨areaIndex (2,7,8),true,(105523/1000000)⟩, ⟨areaIndex (2,3,8),true,(45199/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[57, 188, 7, 10, 25, 200, 199],⟨areaIndex (3,4,7),true,(129371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 192, 10, 198, 56, 38],⟨areaIndex (2,5,8),true,(130971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 193, 16, 196, 46, 47, 10],⟨areaIndex (1,2,8),true,(50437/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[22, 192, 34, 197, 31, 55],⟨areaIndex (0,5,8),true,(121867/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 195],⟨areaIndex (1,3,5),true,(743169/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 196],⟨areaIndex (2,3,5),true,(705373/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 234, 222],⟨areaIndex (0,1,3),true,(160487/500000)⟩⟩, .regular ⟨.polynomial 30,[232, 3, 201],⟨areaIndex (0,4,5),true,(307867/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 230, 198],⟨areaIndex (0,5,9),true,(260431/500000)⟩⟩, .regular ⟨.polynomial 53,[51, 215, 8],⟨areaIndex (2,3,4),true,(32241/100000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 8, 204],⟨areaIndex (2,4,5),true,(360629/1000000)⟩⟩, .regular ⟨.polynomial 32,[217, 18, 47],⟨areaIndex (2,4,9),true,(15447/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(15447/50000)⟩, ⟨areaIndex (2,4,5),true,(360629/1000000)⟩, ⟨areaIndex (2,3,4),true,(32241/100000)⟩,
   ⟨areaIndex (0,5,9),true,(260431/500000)⟩, ⟨areaIndex (0,4,5),true,(307867/1000000)⟩, ⟨areaIndex (0,1,3),true,(160487/500000)⟩,
   ⟨areaIndex (2,3,5),true,(705373/1000000)⟩, ⟨areaIndex (1,3,5),true,(743169/1000000)⟩, ⟨areaIndex (0,5,8),true,(121867/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(50437/500000)⟩, ⟨areaIndex (2,5,8),true,(130971/1000000)⟩, ⟨areaIndex (3,4,7),true,(129371/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[22, 19, 200],⟨areaIndex (2,8,9),true,(31971/100000)⟩⟩, .regular ⟨.polynomial 35,[210, 22, 204],⟨areaIndex (3,5,7),true,(312709/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[208, 28, 205],⟨areaIndex (4,5,7),true,(70937/250000)⟩⟩, .regular ⟨.polynomial 38,[249, 9, 33, 58, 199],⟨areaIndex (1,2,5),true,(115499/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[250, 4, 246, 235, 198],⟨areaIndex (1,2,4),true,(54917/500000)⟩⟩, .regular ⟨.polynomial 39,[1, 225, 236, 11, 37],⟨areaIndex (1,2,3),true,(54841/500000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 4, 234, 12, 193],⟨areaIndex (2,3,7),true,(100889/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 208, 10, 213, 38],⟨areaIndex (0,5,8),true,(62291/500000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 211, 26, 217, 24],⟨areaIndex (1,5,8),true,(74003/500000)⟩⟩, .regular ⟨.polynomial 43,[15, 212, 58, 218, 25],⟨areaIndex (2,5,8),true,(32801/250000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 238, 59, 15, 22, 4, 197],⟨areaIndex (0,2,7),true,(120309/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 239, 8, 5, 229, 18, 199],⟨areaIndex (2,5,7),true,(169387/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(169387/1000000)⟩, ⟨areaIndex (0,2,7),true,(120309/1000000)⟩, ⟨areaIndex (2,5,8),true,(32801/250000)⟩,
   ⟨areaIndex (1,5,8),true,(74003/500000)⟩, ⟨areaIndex (0,5,8),true,(62291/500000)⟩, ⟨areaIndex (2,3,7),true,(100889/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(54841/500000)⟩, ⟨areaIndex (1,2,4),true,(54917/500000)⟩, ⟨areaIndex (1,2,5),true,(115499/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(70937/250000)⟩, ⟨areaIndex (3,5,7),true,(312709/1000000)⟩, ⟨areaIndex (2,8,9),true,(31971/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 54,[9, 232, 214, 14, 45, 5, 164],⟨areaIndex (4,7,9),true,(19193/200000)⟩⟩, .regular ⟨.polynomial 55,[222, 13, 214, 15, 47, 57, 41],⟨areaIndex (3,8,9),true,(77077/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 11, 21, 232, 10, 25, 166],⟨areaIndex (1,4,7),true,(31747/250000)⟩⟩, .regular ⟨.polynomial 14,[20, 221, 22, 252, 258, 227, 208],⟨areaIndex (1,4,8),true,(122269/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[57, 222, 22, 253, 46, 228, 209],⟨areaIndex (2,4,8),true,(139483/1000000)⟩⟩, .regular ⟨.polynomial 48,[51, 254, 20, 229, 256, 223, 210],⟨areaIndex (4,8,9),true,(11989/100000)⟩⟩,
   .regular ⟨.polynomial 56,[20, 220, 236, 52, 11, 51, 50],⟨areaIndex (3,4,7),true,(13187/100000)⟩⟩, .regular ⟨.polynomial 16,[8, 259, 12],⟨areaIndex (0,2,3),true,(157099/500000)⟩⟩,
   .regular ⟨.polynomial 49,[257, 12, 226],⟨areaIndex (0,4,5),true,(155291/500000)⟩⟩, .regular ⟨.polynomial 18,[249, 6, 2],⟨areaIndex (1,3,4),true,(175929/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 13, 228],⟨areaIndex (1,4,5),true,(14531/40000)⟩⟩, .regular ⟨.polynomial 50,[16, 241, 4],⟨areaIndex (2,3,4),true,(325759/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(325759/1000000)⟩, ⟨areaIndex (1,4,5),true,(14531/40000)⟩, ⟨areaIndex (1,3,4),true,(175929/500000)⟩,
   ⟨areaIndex (0,4,5),true,(155291/500000)⟩, ⟨areaIndex (0,2,3),true,(157099/500000)⟩, ⟨areaIndex (3,4,7),true,(13187/100000)⟩,
   ⟨areaIndex (4,8,9),true,(11989/100000)⟩, ⟨areaIndex (2,4,8),true,(139483/1000000)⟩, ⟨areaIndex (1,4,8),true,(122269/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(31747/250000)⟩, ⟨areaIndex (3,8,9),true,(77077/500000)⟩, ⟨areaIndex (4,7,9),true,(19193/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 57,[7, 14, 230],⟨areaIndex (2,4,5),true,(363687/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 44, 227],⟨areaIndex (2,5,9),true,(191787/500000)⟩⟩,
   .regular ⟨.polynomial 21,[235, 12, 227],⟨areaIndex (3,5,9),true,(170077/500000)⟩⟩, .regular ⟨.polynomial 51,[233, 9, 228],⟨areaIndex (4,5,9),true,(30589/100000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(636313/1000000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(69411/100000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(308213/500000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (0,2,5),true,(155291/500000)⟩⟩,
   .regular ⟨.polynomial 26,[38],⟨areaIndex (3,4,5),false,(294627/1000000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(674241/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(636313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[231, 28, 275, 24, 272, 18, 247],⟨areaIndex (4,7,8),true,(12257/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(12257/125000)⟩, ⟨areaIndex (2,3,4),false,(636313/1000000)⟩, ⟨areaIndex (2,4,5),false,(674241/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(294627/1000000)⟩, ⟨areaIndex (0,2,5),true,(155291/500000)⟩, ⟨areaIndex (4,5,9),false,(308213/500000)⟩,
   ⟨areaIndex (2,5,9),false,(69411/100000)⟩, ⟨areaIndex (2,4,9),false,(636313/1000000)⟩, ⟨areaIndex (4,5,9),true,(30589/100000)⟩,
   ⟨areaIndex (3,5,9),true,(170077/500000)⟩, ⟨areaIndex (2,5,9),true,(191787/500000)⟩, ⟨areaIndex (2,4,5),true,(363687/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[228, 242, 28, 273, 41, 14, 43],⟨areaIndex (1,3,8),true,(47529/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[229, 243, 29, 274, 17, 13, 43],⟨areaIndex (2,3,8),true,(366181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[230, 244, 30, 275, 27, 256, 26],⟨areaIndex (2,7,8),true,(21251/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[231, 245, 31, 276, 279, 20, 37],⟨areaIndex (3,7,8),true,(127741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[230, 242, 274, 52, 286, 36, 271],⟨areaIndex (1,2,7),true,(95377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 58, 269, 272, 261, 40],⟨areaIndex (2,7,9),true,(30413/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 23, 260, 35, 38, 49, 19],⟨areaIndex (1,5,7),true,(246521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 24, 261, 36, 52, 6, 27],⟨areaIndex (1,7,8),true,(29019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 25, 262, 37, 196, 258],⟨areaIndex (3,5,7),false,(307943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 26, 263, 38, 11, 12],⟨areaIndex (4,5,7),false,(511857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[198, 44, 34, 39, 292, 51, 289],⟨areaIndex (0,1,7),true,(5423/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[199, 256, 37, 9, 41, 234],⟨areaIndex (1,3,8),false,(734161/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(734161/1000000)⟩, ⟨areaIndex (0,1,7),true,(5423/40000)⟩, ⟨areaIndex (4,5,7),false,(511857/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(307943/500000)⟩, ⟨areaIndex (1,7,8),true,(29019/200000)⟩, ⟨areaIndex (1,5,7),true,(246521/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(30413/250000)⟩, ⟨areaIndex (1,2,7),true,(95377/1000000)⟩, ⟨areaIndex (3,7,8),true,(127741/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(21251/200000)⟩, ⟨areaIndex (2,3,8),true,(366181/1000000)⟩, ⟨areaIndex (1,3,8),true,(47529/125000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 35, 6, 266, 16, 27, 51],⟨areaIndex (0,5,7),true,(68263/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 252, 9, 258, 55, 37],⟨areaIndex (2,5,8),true,(13209/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 253, 14, 256, 45, 46, 9],⟨areaIndex (1,2,8),true,(50929/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[20, 252, 33, 257, 30, 54],⟨areaIndex (0,5,8),true,(125439/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 255],⟨areaIndex (1,3,5),true,(148989/200000)⟩⟩, .regular ⟨.polynomial 28,[14, 256],⟨areaIndex (2,3,5),true,(141221/200000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 294, 282],⟨areaIndex (0,1,3),true,(12863/40000)⟩⟩, .regular ⟨.polynomial 30,[292, 3, 261],⟨areaIndex (0,4,5),true,(311439/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 290, 258],⟨areaIndex (0,5,9),true,(105463/200000)⟩⟩, .regular ⟨.polynomial 58,[40, 7, 263],⟨areaIndex (2,4,5),true,(364573/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[276, 16, 45],⟨areaIndex (2,4,9),true,(310617/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 17, 259],⟨areaIndex (2,8,9),true,(320907/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(320907/1000000)⟩, ⟨areaIndex (2,4,9),true,(310617/1000000)⟩, ⟨areaIndex (2,4,5),true,(364573/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(105463/200000)⟩, ⟨areaIndex (0,4,5),true,(311439/1000000)⟩, ⟨areaIndex (0,1,3),true,(12863/40000)⟩,
   ⟨areaIndex (2,3,5),true,(141221/200000)⟩, ⟨areaIndex (1,3,5),true,(148989/200000)⟩, ⟨areaIndex (0,5,8),true,(125439/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(50929/500000)⟩, ⟨areaIndex (2,5,8),true,(13209/100000)⟩, ⟨areaIndex (0,5,7),true,(68263/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[269, 20, 263],⟨areaIndex (3,5,7),true,(313741/1000000)⟩⟩, .regular ⟨.polynomial 37,[267, 25, 264],⟨areaIndex (4,5,7),true,(35507/125000)⟩⟩,
   .regular ⟨.polynomial 38,[308, 8, 30, 56, 258],⟨areaIndex (1,2,5),true,(14581/125000)⟩⟩, .regular ⟨.polynomial 1,[309, 4, 305, 294, 257],⟨areaIndex (1,2,4),true,(110107/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 284, 295, 10, 34],⟨areaIndex (1,2,3),true,(27559/250000)⟩⟩, .regular ⟨.polynomial 40,[0, 4, 293, 11, 252],⟨areaIndex (2,3,7),true,(1582/15625)⟩⟩,
   .regular ⟨.polynomial 41,[10, 267, 9, 272, 35],⟨areaIndex (0,5,8),true,(63271/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 270, 24, 276, 22],⟨areaIndex (1,5,8),true,(149713/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 271, 56, 277, 23],⟨areaIndex (2,5,8),true,(132201/1000000)⟩⟩, .regular ⟨.polynomial 44,[37, 297, 57, 14, 20, 4, 256],⟨areaIndex (0,2,7),true,(6109/50000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 298, 8, 5, 288, 17, 258],⟨areaIndex (2,5,7),true,(85151/500000)⟩⟩, .regular ⟨.polynomial 54,[9, 291, 273, 47, 43, 5, 223],⟨areaIndex (4,7,9),true,(48337/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(48337/500000)⟩, ⟨areaIndex (2,5,7),true,(85151/500000)⟩, ⟨areaIndex (0,2,7),true,(6109/50000)⟩,
   ⟨areaIndex (2,5,8),true,(132201/1000000)⟩, ⟨areaIndex (1,5,8),true,(149713/1000000)⟩, ⟨areaIndex (0,5,8),true,(63271/500000)⟩,
   ⟨areaIndex (2,3,7),true,(1582/15625)⟩, ⟨areaIndex (1,2,3),true,(27559/250000)⟩, ⟨areaIndex (1,2,4),true,(110107/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(14581/125000)⟩, ⟨areaIndex (4,5,7),true,(35507/125000)⟩, ⟨areaIndex (3,5,7),true,(313741/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 55,[281, 13, 273, 48, 45, 55, 38],⟨areaIndex (3,8,9),true,(79073/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 11, 20, 291, 10, 54, 225],⟨areaIndex (1,4,7),true,(127867/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 280, 21, 311, 317, 286, 267],⟨areaIndex (1,4,8),true,(122521/1000000)⟩⟩, .regular ⟨.polynomial 47,[55, 281, 21, 312, 43, 287, 268],⟨areaIndex (2,4,8),true,(35157/250000)⟩⟩,
   .regular ⟨.polynomial 48,[49, 313, 19, 288, 315, 282, 269],⟨areaIndex (4,8,9),true,(60571/500000)⟩⟩, .regular ⟨.polynomial 56,[53, 279, 295, 50, 11, 49, 47],⟨areaIndex (3,4,7),true,(133841/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 318, 12],⟨areaIndex (0,2,3),true,(79107/250000)⟩⟩, .regular ⟨.polynomial 49,[316, 12, 285],⟨areaIndex (0,4,5),true,(156271/500000)⟩⟩,
   .regular ⟨.polynomial 18,[308, 6, 2],⟨areaIndex (1,3,4),true,(88677/250000)⟩⟩, .regular ⟨.polynomial 19,[6, 13, 287],⟨areaIndex (1,4,5),true,(182617/500000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 300, 4],⟨areaIndex (2,3,4),true,(328089/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 14, 289],⟨areaIndex (2,4,5),true,(365829/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(365829/1000000)⟩, ⟨areaIndex (2,3,4),true,(328089/1000000)⟩, ⟨areaIndex (1,4,5),true,(182617/500000)⟩,
   ⟨areaIndex (1,3,4),true,(88677/250000)⟩, ⟨areaIndex (0,4,5),true,(156271/500000)⟩, ⟨areaIndex (0,2,3),true,(79107/250000)⟩,
   ⟨areaIndex (3,4,7),true,(133841/1000000)⟩, ⟨areaIndex (4,8,9),true,(60571/500000)⟩, ⟨areaIndex (2,4,8),true,(35157/250000)⟩,
   ⟨areaIndex (1,4,8),true,(122521/1000000)⟩, ⟨areaIndex (1,4,7),true,(127867/1000000)⟩, ⟨areaIndex (3,8,9),true,(79073/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[13, 42, 286],⟨areaIndex (2,5,9),true,(192477/500000)⟩⟩, .regular ⟨.polynomial 21,[294, 12, 286],⟨areaIndex (3,5,9),true,(172073/500000)⟩⟩,
   .regular ⟨.polynomial 51,[292, 9, 287],⟨areaIndex (4,5,9),true,(153571/500000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(634171/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(346429/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(307523/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (0,2,5),true,(156271/500000)⟩⟩, .regular ⟨.polynomial 26,[37],⟨areaIndex (3,4,5),false,(58779/200000)⟩⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(671911/1000000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(634171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[290, 28, 334, 24, 331, 18, 306],⟨areaIndex (4,7,8),true,(4909/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[287, 301, 28, 332, 40, 14, 42],⟨areaIndex (1,3,8),true,(381457/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(381457/1000000)⟩, ⟨areaIndex (4,7,8),true,(4909/50000)⟩, ⟨areaIndex (2,3,4),false,(634171/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(671911/1000000)⟩, ⟨areaIndex (3,4,5),false,(58779/200000)⟩, ⟨areaIndex (0,2,5),true,(156271/500000)⟩,
   ⟨areaIndex (4,5,9),false,(307523/500000)⟩, ⟨areaIndex (2,5,9),false,(346429/500000)⟩, ⟨areaIndex (2,4,9),false,(634171/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(153571/500000)⟩, ⟨areaIndex (3,5,9),true,(172073/500000)⟩, ⟨areaIndex (2,5,9),true,(192477/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[288, 302, 29, 333, 17, 13, 42],⟨areaIndex (2,3,8),true,(368269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[289, 303, 30, 334, 27, 315, 26],⟨areaIndex (2,7,8),true,(106611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[290, 304, 31, 335, 338, 20, 37],⟨areaIndex (3,7,8),true,(128321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[289, 301, 333, 50, 345, 36, 330],⟨areaIndex (1,2,7),true,(47749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[52, 1, 56, 328, 331, 320, 40],⟨areaIndex (2,7,9),true,(12187/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 23, 319, 35, 38, 48, 19],⟨areaIndex (1,5,7),true,(124237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 24, 320, 36, 51, 6, 27],⟨areaIndex (1,7,8),true,(146159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 25, 321, 37, 255, 317],⟨areaIndex (3,5,7),false,(614337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 26, 322, 38, 11, 12],⟨areaIndex (4,5,7),false,(509203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[257, 44, 34, 39, 351, 50, 348],⟨areaIndex (0,1,7),true,(67959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[258, 315, 37, 9, 41, 293],⟨areaIndex (1,3,8),false,(91627/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 35, 6, 325, 16, 27, 50],⟨areaIndex (0,5,7),true,(172019/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(172019/500000)⟩, ⟨areaIndex (1,3,8),false,(91627/125000)⟩, ⟨areaIndex (0,1,7),true,(67959/500000)⟩,
   ⟨areaIndex (4,5,7),false,(509203/1000000)⟩, ⟨areaIndex (3,5,7),false,(614337/1000000)⟩, ⟨areaIndex (1,7,8),true,(146159/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(124237/500000)⟩, ⟨areaIndex (2,7,9),true,(12187/100000)⟩, ⟨areaIndex (1,2,7),true,(47749/500000)⟩,
   ⟨areaIndex (3,7,8),true,(128321/1000000)⟩, ⟨areaIndex (2,7,8),true,(106611/1000000)⟩, ⟨areaIndex (2,3,8),true,(368269/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 311, 9, 317, 55, 6],⟨areaIndex (1,5,8),true,(75193/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 312, 10, 318, 55, 38],⟨areaIndex (2,5,8),true,(2073/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 313, 15, 316, 46, 47, 10],⟨areaIndex (1,2,8),true,(25561/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[21, 312, 34, 317, 31, 54],⟨areaIndex (0,5,8),true,(126993/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 315],⟨areaIndex (1,3,5),true,(746009/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 316],⟨areaIndex (2,3,5),true,(706461/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 354, 342],⟨areaIndex (0,1,3),true,(160959/500000)⟩⟩, .regular ⟨.polynomial 30,[352, 3, 321],⟨areaIndex (0,4,5),true,(312993/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 350, 318],⟨areaIndex (0,5,9),true,(265019/500000)⟩⟩, .regular ⟨.polynomial 59,[42, 8, 323],⟨areaIndex (1,4,5),true,(365907/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 8, 324],⟨areaIndex (2,4,5),true,(3663/10000)⟩⟩, .regular ⟨.polynomial 32,[337, 18, 47],⟨areaIndex (2,4,9),true,(38943/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(38943/125000)⟩, ⟨areaIndex (2,4,5),true,(3663/10000)⟩, ⟨areaIndex (1,4,5),true,(365907/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(265019/500000)⟩, ⟨areaIndex (0,4,5),true,(312993/1000000)⟩, ⟨areaIndex (0,1,3),true,(160959/500000)⟩,
   ⟨areaIndex (2,3,5),true,(706461/1000000)⟩, ⟨areaIndex (1,3,5),true,(746009/1000000)⟩, ⟨areaIndex (0,5,8),true,(126993/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(25561/250000)⟩, ⟨areaIndex (2,5,8),true,(2073/15625)⟩, ⟨areaIndex (1,5,8),true,(75193/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 34,[22, 19, 320],⟨areaIndex (2,8,9),true,(321481/1000000)⟩⟩, .regular ⟨.polynomial 35,[330, 22, 324],⟨areaIndex (3,5,7),true,(314321/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[328, 27, 325],⟨areaIndex (4,5,7),true,(14209/50000)⟩⟩, .regular ⟨.polynomial 60,[8, 5, 366, 42, 310],⟨areaIndex (0,1,4),true,(38069/250000)⟩⟩,
   .regular ⟨.polynomial 38,[370, 10, 33, 59, 320],⟨areaIndex (1,2,5),true,(117141/1000000)⟩⟩, .regular ⟨.polynomial 1,[371, 5, 367, 356, 319],⟨areaIndex (1,2,4),true,(55129/500000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 346, 357, 12, 37],⟨areaIndex (1,2,3),true,(110549/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 5, 355, 13, 314],⟨areaIndex (2,3,7),true,(20289/200000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 329, 11, 334, 38],⟨areaIndex (0,5,8),true,(127473/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 332, 27, 338, 25],⟨areaIndex (1,5,8),true,(150547/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 333, 59, 339, 26],⟨areaIndex (2,5,8),true,(66363/500000)⟩⟩, .regular ⟨.polynomial 44,[40, 359, 60, 16, 23, 4, 318],⟨areaIndex (0,2,7),true,(123133/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(123133/1000000)⟩, ⟨areaIndex (2,5,8),true,(66363/500000)⟩, ⟨areaIndex (1,5,8),true,(150547/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(127473/1000000)⟩, ⟨areaIndex (2,3,7),true,(20289/200000)⟩, ⟨areaIndex (1,2,3),true,(110549/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(55129/500000)⟩, ⟨areaIndex (1,2,5),true,(117141/1000000)⟩, ⟨areaIndex (0,1,4),true,(38069/250000)⟩,
   ⟨areaIndex (4,5,7),true,(14209/50000)⟩, ⟨areaIndex (3,5,7),true,(314321/1000000)⟩, ⟨areaIndex (2,8,9),true,(321481/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 7,[13, 360, 9, 5, 350, 19, 320],⟨areaIndex (2,5,7),true,(170761/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 353, 335, 50, 46, 5, 285],⟨areaIndex (4,7,9),true,(24283/250000)⟩⟩,
   .regular ⟨.polynomial 55,[343, 14, 335, 51, 48, 58, 41],⟨areaIndex (3,8,9),true,(2007/12500)⟩⟩, .regular ⟨.polynomial 46,[8, 12, 22, 353, 10, 57, 287],⟨areaIndex (1,4,7),true,(25683/200000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 342, 23, 373, 379, 348, 329],⟨areaIndex (1,4,8),true,(122669/1000000)⟩⟩, .regular ⟨.polynomial 47,[58, 343, 23, 374, 46, 349, 330],⟨areaIndex (2,4,8),true,(35277/250000)⟩⟩,
   .regular ⟨.polynomial 48,[52, 375, 21, 350, 377, 344, 331],⟨areaIndex (4,8,9),true,(121851/1000000)⟩⟩, .regular ⟨.polynomial 56,[56, 341, 357, 53, 11, 52, 50],⟨areaIndex (3,4,7),true,(67601/500000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 380, 12],⟨areaIndex (0,2,3),true,(158789/500000)⟩⟩, .regular ⟨.polynomial 49,[378, 12, 347],⟨areaIndex (0,4,5),true,(313473/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[370, 6, 2],⟨areaIndex (1,3,4),true,(356617/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 13, 349],⟨areaIndex (1,4,5),true,(45777/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(45777/125000)⟩, ⟨areaIndex (1,3,4),true,(356617/1000000)⟩, ⟨areaIndex (0,4,5),true,(313473/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(158789/500000)⟩, ⟨areaIndex (3,4,7),true,(67601/500000)⟩, ⟨areaIndex (4,8,9),true,(121851/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(35277/250000)⟩, ⟨areaIndex (1,4,8),true,(122669/1000000)⟩, ⟨areaIndex (1,4,7),true,(25683/200000)⟩,
   ⟨areaIndex (3,8,9),true,(2007/12500)⟩, ⟨areaIndex (4,7,9),true,(24283/250000)⟩, ⟨areaIndex (2,5,7),true,(170761/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[16, 362, 4],⟨areaIndex (2,3,4),true,(329647/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 14, 351],⟨areaIndex (2,4,5),true,(183417/500000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 45, 348],⟨areaIndex (2,5,9),true,(385631/1000000)⟩⟩, .regular ⟨.polynomial 21,[356, 12, 348],⟨areaIndex (3,5,9),true,(1083/3125)⟩⟩,
   .regular ⟨.polynomial 51,[354, 9, 349],⟨areaIndex (4,5,9),true,(307851/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(316583/500000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(692149/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(614369/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (0,2,5),true,(313473/1000000)⟩⟩, .regular ⟨.polynomial 26,[39],⟨areaIndex (3,4,5),false,(293539/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(670353/1000000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(316583/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(316583/500000)⟩, ⟨areaIndex (2,4,5),false,(670353/1000000)⟩, ⟨areaIndex (3,4,5),false,(293539/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(313473/1000000)⟩, ⟨areaIndex (4,5,9),false,(614369/1000000)⟩, ⟨areaIndex (2,5,9),false,(692149/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(316583/500000)⟩, ⟨areaIndex (4,5,9),true,(307851/1000000)⟩, ⟨areaIndex (3,5,9),true,(1083/3125)⟩,
   ⟨areaIndex (2,5,9),true,(385631/1000000)⟩, ⟨areaIndex (2,4,5),true,(183417/500000)⟩, ⟨areaIndex (2,3,4),true,(329647/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[352, 28, 396, 24, 393, 18, 368],⟨areaIndex (4,7,8),true,(12279/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[349, 363, 28, 394, 42, 14, 44],⟨areaIndex (1,3,8),true,(382209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[350, 364, 29, 395, 17, 13, 44],⟨areaIndex (2,3,8),true,(369403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[351, 365, 30, 396, 27, 377, 26],⟨areaIndex (2,7,8),true,(13349/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[352, 366, 31, 397, 400, 20, 38],⟨areaIndex (3,7,8),true,(64343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[351, 363, 395, 53, 407, 36, 392],⟨areaIndex (1,2,7),true,(1911/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[55, 1, 59, 390, 393, 382, 41],⟨areaIndex (2,7,9),true,(30497/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 23, 381, 35, 409, 48, 39],⟨areaIndex (0,1,7),true,(3403/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 24, 382, 36, 39, 51, 20],⟨areaIndex (1,5,7),true,(31177/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 25, 383, 37, 54, 7, 28],⟨areaIndex (1,7,8),true,(146637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 26, 384, 38, 318, 380],⟨areaIndex (3,5,7),false,(613561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 27, 385, 39, 12, 13],⟨areaIndex (4,5,7),false,(126901/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(126901/250000)⟩, ⟨areaIndex (3,5,7),false,(613561/1000000)⟩, ⟨areaIndex (1,7,8),true,(146637/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(31177/125000)⟩, ⟨areaIndex (0,1,7),true,(3403/25000)⟩, ⟨areaIndex (2,7,9),true,(30497/250000)⟩,
   ⟨areaIndex (1,2,7),true,(1911/20000)⟩, ⟨areaIndex (3,7,8),true,(64343/500000)⟩, ⟨areaIndex (2,7,8),true,(13349/125000)⟩,
   ⟨areaIndex (2,3,8),true,(369403/1000000)⟩, ⟨areaIndex (1,3,8),true,(382209/1000000)⟩, ⟨areaIndex (4,7,8),true,(12279/125000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[320, 377, 37, 9, 41, 355],⟨areaIndex (1,3,8),false,(732411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 35, 6, 387, 16, 27, 52],⟨areaIndex (0,5,7),true,(172641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 373, 9, 379, 57, 5],⟨areaIndex (1,5,8),true,(943/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 374, 10, 380, 57, 38],⟨areaIndex (2,5,8),true,(33241/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 375, 15, 378, 46, 47, 10],⟨areaIndex (1,2,8),true,(102423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[21, 374, 34, 379, 31, 56],⟨areaIndex (0,5,8),true,(63843/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 377],⟨areaIndex (1,3,5),true,(746487/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 378],⟨areaIndex (2,3,5),true,(353321/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 416, 404],⟨areaIndex (0,1,3),true,(8053/25000)⟩⟩, .regular ⟨.polynomial 30,[414, 3, 383],⟨areaIndex (0,4,5),true,(156843/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 412, 380],⟨areaIndex (0,5,9),true,(265641/500000)⟩⟩, .regular ⟨.polynomial 59,[42, 8, 385],⟨areaIndex (1,4,5),true,(366549/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(366549/1000000)⟩, ⟨areaIndex (0,5,9),true,(265641/500000)⟩, ⟨areaIndex (0,4,5),true,(156843/500000)⟩,
   ⟨areaIndex (0,1,3),true,(8053/25000)⟩, ⟨areaIndex (2,3,5),true,(353321/500000)⟩, ⟨areaIndex (1,3,5),true,(746487/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(63843/500000)⟩, ⟨areaIndex (1,2,8),true,(102423/1000000)⟩, ⟨areaIndex (2,5,8),true,(33241/250000)⟩,
   ⟨areaIndex (1,5,8),true,(943/6250)⟩, ⟨areaIndex (0,5,7),true,(172641/500000)⟩, ⟨areaIndex (1,3,8),false,(732411/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 58,[42, 8, 386],⟨areaIndex (2,4,5),true,(11471/31250)⟩⟩, .regular ⟨.polynomial 32,[399, 18, 47],⟨areaIndex (2,4,9),true,(7803/25000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 19, 382],⟨areaIndex (2,8,9),true,(16089/50000)⟩⟩, .regular ⟨.polynomial 35,[392, 22, 386],⟨areaIndex (3,5,7),true,(157343/500000)⟩⟩,
   .regular ⟨.polynomial 37,[390, 27, 387],⟨areaIndex (4,5,7),true,(35529/125000)⟩⟩, .regular ⟨.polynomial 60,[8, 5, 428, 42, 372],⟨areaIndex (0,1,4),true,(152739/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[432, 10, 33, 59, 382],⟨areaIndex (1,2,5),true,(29349/250000)⟩⟩, .regular ⟨.polynomial 1,[433, 5, 429, 418, 381],⟨areaIndex (1,2,4),true,(6897/62500)⟩⟩,
   .regular ⟨.polynomial 39,[1, 408, 419, 12, 37],⟨areaIndex (1,2,3),true,(110721/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 5, 417, 13, 376],⟨areaIndex (2,3,7),true,(50779/500000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 391, 11, 396, 38],⟨areaIndex (0,5,8),true,(63953/500000)⟩⟩, .regular ⟨.polynomial 42,[16, 394, 26, 400, 24],⟨areaIndex (1,5,8),true,(150953/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(150953/1000000)⟩, ⟨areaIndex (0,5,8),true,(63953/500000)⟩, ⟨areaIndex (2,3,7),true,(50779/500000)⟩,
   ⟨areaIndex (1,2,3),true,(110721/1000000)⟩, ⟨areaIndex (1,2,4),true,(6897/62500)⟩, ⟨areaIndex (1,2,5),true,(29349/250000)⟩,
   ⟨areaIndex (0,1,4),true,(152739/1000000)⟩, ⟨areaIndex (4,5,7),true,(35529/125000)⟩, ⟨areaIndex (3,5,7),true,(157343/500000)⟩,
   ⟨areaIndex (2,8,9),true,(16089/50000)⟩, ⟨areaIndex (2,4,9),true,(7803/25000)⟩, ⟨areaIndex (2,4,5),true,(11471/31250)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 43,[16, 395, 59, 401, 25],⟨areaIndex (2,5,8),true,(132991/1000000)⟩⟩, .regular ⟨.polynomial 44,[40, 421, 60, 16, 23, 4, 380],⟨areaIndex (0,2,7),true,(123603/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 422, 9, 5, 412, 19, 382],⟨areaIndex (2,5,7),true,(170977/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 415, 397, 50, 46, 5, 347],⟨areaIndex (4,7,9),true,(19483/200000)⟩⟩,
   .regular ⟨.polynomial 55,[405, 14, 397, 51, 48, 58, 41],⟨areaIndex (3,8,9),true,(2531/15625)⟩⟩, .regular ⟨.polynomial 46,[8, 12, 22, 415, 10, 57, 349],⟨areaIndex (1,4,7),true,(64369/500000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 404, 23, 435, 441, 410, 391],⟨areaIndex (1,4,8),true,(122741/1000000)⟩⟩, .regular ⟨.polynomial 47,[58, 405, 23, 436, 46, 411, 392],⟨areaIndex (2,4,8),true,(141347/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[52, 437, 21, 412, 439, 406, 393],⟨areaIndex (4,8,9),true,(61119/500000)⟩⟩, .regular ⟨.polynomial 56,[56, 403, 419, 53, 11, 52, 50],⟨areaIndex (3,4,7),true,(34007/250000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 442, 12],⟨areaIndex (0,2,3),true,(318161/1000000)⟩⟩, .regular ⟨.polynomial 49,[440, 12, 409],⟨areaIndex (0,4,5),true,(156953/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(156953/500000)⟩, ⟨areaIndex (0,2,3),true,(318161/1000000)⟩, ⟨areaIndex (3,4,7),true,(34007/250000)⟩,
   ⟨areaIndex (4,8,9),true,(61119/500000)⟩, ⟨areaIndex (2,4,8),true,(141347/1000000)⟩, ⟨areaIndex (1,4,8),true,(122741/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(64369/500000)⟩, ⟨areaIndex (3,8,9),true,(2531/15625)⟩, ⟨areaIndex (4,7,9),true,(19483/200000)⟩,
   ⟨areaIndex (2,5,7),true,(170977/1000000)⟩, ⟨areaIndex (0,2,7),true,(123603/1000000)⟩, ⟨areaIndex (2,5,8),true,(132991/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 18,[432, 6, 2],⟨areaIndex (1,3,4),true,(178883/500000)⟩⟩, .regular ⟨.polynomial 19,[6, 13, 411],⟨areaIndex (1,4,5),true,(183347/500000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 424, 4],⟨areaIndex (2,3,4),true,(165293/500000)⟩⟩, .regular ⟨.polynomial 57,[7, 14, 413],⟨areaIndex (2,4,5),true,(183669/500000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 45, 410],⟨areaIndex (2,5,9),true,(77193/200000)⟩⟩, .regular ⟨.polynomial 21,[418, 12, 410],⟨areaIndex (3,5,9),true,(21749/62500)⟩⟩,
   .regular ⟨.polynomial 51,[416, 9, 411],⟨areaIndex (4,5,9),true,(154119/500000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(316331/500000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(345881/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(122807/200000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (0,2,5),true,(156953/500000)⟩⟩, .regular ⟨.polynomial 26,[39],⟨areaIndex (3,4,5),false,(146679/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(146679/500000)⟩, ⟨areaIndex (0,2,5),true,(156953/500000)⟩, ⟨areaIndex (4,5,9),false,(122807/200000)⟩,
   ⟨areaIndex (2,5,9),false,(345881/500000)⟩, ⟨areaIndex (2,4,9),false,(316331/500000)⟩, ⟨areaIndex (4,5,9),true,(154119/500000)⟩,
   ⟨areaIndex (3,5,9),true,(21749/62500)⟩, ⟨areaIndex (2,5,9),true,(77193/200000)⟩, ⟨areaIndex (2,4,5),true,(183669/500000)⟩,
   ⟨areaIndex (2,3,4),true,(165293/500000)⟩, ⟨areaIndex (1,4,5),true,(183347/500000)⟩, ⟨areaIndex (1,3,4),true,(178883/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(334707/500000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(316331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[414, 28, 458, 24, 455, 18, 430],⟨areaIndex (4,7,8),true,(49129/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[411, 425, 28, 456, 42, 14, 44],⟨areaIndex (1,3,8),true,(191317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[412, 426, 29, 457, 17, 13, 44],⟨areaIndex (2,3,8),true,(74001/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[413, 427, 30, 458, 27, 439, 26],⟨areaIndex (2,7,8),true,(106879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[414, 428, 31, 459, 462, 20, 38],⟨areaIndex (3,7,8),true,(128903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[413, 425, 457, 53, 469, 36, 454],⟨areaIndex (1,2,7),true,(95577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[55, 1, 58, 452, 455, 444, 41],⟨areaIndex (2,7,9),true,(2441/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 23, 443, 35, 471, 48, 39],⟨areaIndex (0,1,7),true,(136269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 24, 444, 36, 39, 51, 20],⟨areaIndex (1,5,7),true,(249889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 25, 445, 37, 54, 7, 28],⟨areaIndex (1,7,8),true,(73437/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(73437/500000)⟩, ⟨areaIndex (1,5,7),true,(249889/1000000)⟩, ⟨areaIndex (0,1,7),true,(136269/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(2441/20000)⟩, ⟨areaIndex (1,2,7),true,(95577/1000000)⟩, ⟨areaIndex (3,7,8),true,(128903/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(106879/1000000)⟩, ⟨areaIndex (2,3,8),true,(74001/200000)⟩, ⟨areaIndex (1,3,8),true,(191317/500000)⟩,
   ⟨areaIndex (4,7,8),true,(49129/500000)⟩, ⟨areaIndex (2,3,4),false,(316331/500000)⟩, ⟨areaIndex (2,4,5),false,(334707/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 26, 446, 38, 380, 442],⟨areaIndex (3,5,7),false,(153287/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 27, 447, 39, 12, 13],⟨areaIndex (4,5,7),false,(506677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[382, 439, 37, 9, 41, 417],⟨areaIndex (1,3,8),false,(91513/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 35, 6, 449, 16, 27, 52],⟨areaIndex (0,5,7),true,(345859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 435, 9, 441, 57, 5],⟨areaIndex (1,5,8),true,(75563/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 436, 10, 442, 57, 38],⟨areaIndex (2,5,8),true,(133113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 437, 15, 440, 46, 47, 10],⟨areaIndex (1,2,8),true,(2563/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[21, 436, 34, 441, 31, 56],⟨areaIndex (0,5,8),true,(128009/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 439],⟨areaIndex (1,3,5),true,(186681/250000)⟩⟩, .regular ⟨.polynomial 28,[15, 440],⟨areaIndex (2,3,5),true,(706729/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 478, 466],⟨areaIndex (0,1,3),true,(322269/1000000)⟩⟩, .regular ⟨.polynomial 30,[476, 3, 445],⟨areaIndex (0,4,5),true,(314009/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(314009/1000000)⟩, ⟨areaIndex (0,1,3),true,(322269/1000000)⟩, ⟨areaIndex (2,3,5),true,(706729/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(186681/250000)⟩, ⟨areaIndex (0,5,8),true,(128009/1000000)⟩, ⟨areaIndex (1,2,8),true,(2563/25000)⟩,
   ⟨areaIndex (2,5,8),true,(133113/1000000)⟩, ⟨areaIndex (1,5,8),true,(75563/500000)⟩, ⟨areaIndex (0,5,7),true,(345859/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(91513/125000)⟩, ⟨areaIndex (4,5,7),false,(506677/1000000)⟩, ⟨areaIndex (3,5,7),false,(153287/250000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 31,[8, 474, 442],⟨areaIndex (0,5,9),true,(531859/1000000)⟩⟩, .regular ⟨.polynomial 59,[42, 8, 447],⟨areaIndex (1,4,5),true,(366867/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 8, 448],⟨areaIndex (2,4,5),true,(18373/50000)⟩⟩, .regular ⟨.polynomial 32,[461, 18, 47],⟨areaIndex (2,4,9),true,(62493/200000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 19, 444],⟨areaIndex (2,8,9),true,(321929/1000000)⟩⟩, .regular ⟨.polynomial 35,[454, 22, 448],⟨areaIndex (3,5,7),true,(314903/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[452, 27, 449],⟨areaIndex (4,5,7),true,(142129/500000)⟩⟩, .regular ⟨.polynomial 60,[8, 5, 490, 42, 434],⟨areaIndex (0,1,4),true,(76503/500000)⟩⟩,
   .regular ⟨.polynomial 38,[494, 10, 33, 59, 444],⟨areaIndex (1,2,5),true,(29381/250000)⟩⟩, .regular ⟨.polynomial 1,[495, 5, 491, 480, 443],⟨areaIndex (1,2,4),true,(13801/125000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 470, 481, 12, 37],⟨areaIndex (1,2,3),true,(110811/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 5, 479, 13, 438],⟨areaIndex (2,3,7),true,(101619/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(101619/1000000)⟩, ⟨areaIndex (1,2,3),true,(110811/1000000)⟩, ⟨areaIndex (1,2,4),true,(13801/125000)⟩,
   ⟨areaIndex (1,2,5),true,(29381/250000)⟩, ⟨areaIndex (0,1,4),true,(76503/500000)⟩, ⟨areaIndex (4,5,7),true,(142129/500000)⟩,
   ⟨areaIndex (3,5,7),true,(314903/1000000)⟩, ⟨areaIndex (2,8,9),true,(321929/1000000)⟩, ⟨areaIndex (2,4,9),true,(62493/200000)⟩,
   ⟨areaIndex (2,4,5),true,(18373/50000)⟩, ⟨areaIndex (1,4,5),true,(366867/1000000)⟩, ⟨areaIndex (0,5,9),true,(531859/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 41,[12, 453, 11, 458, 38],⟨areaIndex (0,5,8),true,(8007/62500)⟩⟩, .regular ⟨.polynomial 42,[16, 456, 26, 462, 24],⟨areaIndex (1,5,8),true,(75581/500000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 457, 59, 463, 25],⟨areaIndex (2,5,8),true,(133127/1000000)⟩⟩, .regular ⟨.polynomial 44,[40, 483, 60, 16, 23, 4, 442],⟨areaIndex (0,2,7),true,(30959/250000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 484, 9, 5, 474, 19, 444],⟨areaIndex (2,5,7),true,(171087/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 477, 459, 50, 46, 5, 409],⟨areaIndex (4,7,9),true,(48789/500000)⟩⟩,
   .regular ⟨.polynomial 55,[467, 14, 459, 51, 48, 58, 41],⟨areaIndex (3,8,9),true,(81407/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 12, 22, 477, 10, 57, 411],⟨areaIndex (1,4,7),true,(3223/25000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 466, 23, 497, 503, 472, 453],⟨areaIndex (1,4,8),true,(61391/500000)⟩⟩, .regular ⟨.polynomial 47,[58, 467, 23, 498, 46, 473, 454],⟨areaIndex (2,4,8),true,(17683/125000)⟩⟩,
   .regular ⟨.polynomial 48,[52, 499, 21, 474, 501, 468, 455],⟨areaIndex (4,8,9),true,(122449/1000000)⟩⟩, .regular ⟨.polynomial 56,[56, 465, 481, 53, 11, 52, 50],⟨areaIndex (3,4,7),true,(68253/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(68253/500000)⟩, ⟨areaIndex (4,8,9),true,(122449/1000000)⟩, ⟨areaIndex (2,4,8),true,(17683/125000)⟩,
   ⟨areaIndex (1,4,8),true,(61391/500000)⟩, ⟨areaIndex (1,4,7),true,(3223/25000)⟩, ⟨areaIndex (3,8,9),true,(81407/500000)⟩,
   ⟨areaIndex (4,7,9),true,(48789/500000)⟩, ⟨areaIndex (2,5,7),true,(171087/1000000)⟩, ⟨areaIndex (0,2,7),true,(30959/250000)⟩,
   ⟨areaIndex (2,5,8),true,(133127/1000000)⟩, ⟨areaIndex (1,5,8),true,(75581/500000)⟩, ⟨areaIndex (0,5,8),true,(8007/62500)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 16,[8, 504, 12],⟨areaIndex (0,2,3),true,(63691/200000)⟩⟩, .regular ⟨.polynomial 49,[502, 12, 471],⟨areaIndex (0,4,5),true,(4908/15625)⟩⟩,
   .regular ⟨.polynomial 18,[494, 6, 2],⟨areaIndex (1,3,4),true,(179213/500000)⟩⟩, .regular ⟨.polynomial 19,[6, 13, 473],⟨areaIndex (1,4,5),true,(11467/31250)⟩⟩,
   .regular ⟨.polynomial 50,[16, 486, 4],⟨areaIndex (2,3,4),true,(2649/8000)⟩⟩, .regular ⟨.polynomial 57,[7, 14, 475],⟨areaIndex (2,4,5),true,(367591/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 45, 472],⟨areaIndex (2,5,9),true,(386137/1000000)⟩⟩, .regular ⟨.polynomial 21,[480, 12, 472],⟨areaIndex (3,5,9),true,(174407/500000)⟩⟩,
   .regular ⟨.polynomial 51,[478, 9, 473],⟨areaIndex (4,5,9),true,(308449/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(632409/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(691551/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(613863/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(613863/1000000)⟩, ⟨areaIndex (2,5,9),false,(691551/1000000)⟩, ⟨areaIndex (2,4,9),false,(632409/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(308449/1000000)⟩, ⟨areaIndex (3,5,9),true,(174407/500000)⟩, ⟨areaIndex (2,5,9),true,(386137/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(367591/1000000)⟩, ⟨areaIndex (2,3,4),true,(2649/8000)⟩, ⟨areaIndex (1,4,5),true,(11467/31250)⟩,
   ⟨areaIndex (1,3,4),true,(179213/500000)⟩, ⟨areaIndex (0,4,5),true,(4908/15625)⟩, ⟨areaIndex (0,2,3),true,(63691/200000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 25,[10],⟨areaIndex (0,2,5),true,(4908/15625)⟩⟩, .regular ⟨.polynomial 26,[39],⟨areaIndex (3,4,5),false,(293271/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(5351/8000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(632409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[476, 28, 520, 24, 517, 18, 492],⟨areaIndex (4,7,8),true,(98271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[473, 487, 28, 518, 42, 14, 44],⟨areaIndex (1,3,8),true,(191447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[474, 488, 29, 519, 17, 13, 44],⟨areaIndex (2,3,8),true,(370319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[475, 489, 30, 520, 27, 501, 26],⟨areaIndex (2,7,8),true,(106923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[476, 490, 31, 521, 524, 20, 38],⟨areaIndex (3,7,8),true,(129027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[475, 487, 519, 53, 531, 36, 516],⟨areaIndex (1,2,7),true,(95591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[55, 1, 58, 514, 517, 506, 41],⟨areaIndex (2,7,9),true,(122081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 23, 505, 35, 533, 48, 39],⟨areaIndex (0,1,7),true,(136357/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(136357/1000000)⟩, ⟨areaIndex (2,7,9),true,(122081/1000000)⟩, ⟨areaIndex (1,2,7),true,(95591/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(129027/1000000)⟩, ⟨areaIndex (2,7,8),true,(106923/1000000)⟩, ⟨areaIndex (2,3,8),true,(370319/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(191447/500000)⟩, ⟨areaIndex (4,7,8),true,(98271/1000000)⟩, ⟨areaIndex (2,3,4),false,(632409/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(5351/8000)⟩, ⟨areaIndex (3,4,5),false,(293271/1000000)⟩, ⟨areaIndex (0,2,5),true,(4908/15625)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 24, 506, 36, 39, 51, 20],⟨areaIndex (1,5,7),true,(25013/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 25, 507, 37, 54, 7, 28],⟨areaIndex (1,7,8),true,(73503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 26, 508, 38, 442, 504],⟨areaIndex (3,5,7),false,(306467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 27, 509, 39, 12, 13],⟨areaIndex (4,5,7),false,(253081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[444, 501, 37, 9, 41, 479],⟨areaIndex (1,3,8),false,(365973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 35, 6, 511, 16, 27, 52],⟨areaIndex (0,5,7),true,(346133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 497, 9, 503, 57, 5],⟨areaIndex (1,5,8),true,(151251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 498, 10, 504, 57, 38],⟨areaIndex (2,5,8),true,(13319/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 499, 15, 502, 46, 47, 10],⟨areaIndex (1,2,8),true,(102571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[21, 498, 34, 503, 31, 56],⟨areaIndex (0,5,8),true,(32041/250000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 501],⟨areaIndex (1,3,5),true,(93357/125000)⟩⟩, .regular ⟨.polynomial 28,[15, 502],⟨areaIndex (2,3,5),true,(706773/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(706773/1000000)⟩, ⟨areaIndex (1,3,5),true,(93357/125000)⟩, ⟨areaIndex (0,5,8),true,(32041/250000)⟩,
   ⟨areaIndex (1,2,8),true,(102571/1000000)⟩, ⟨areaIndex (2,5,8),true,(13319/100000)⟩, ⟨areaIndex (1,5,8),true,(151251/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(346133/1000000)⟩, ⟨areaIndex (1,3,8),false,(365973/500000)⟩, ⟨areaIndex (4,5,7),false,(253081/500000)⟩,
   ⟨areaIndex (3,5,7),false,(306467/500000)⟩, ⟨areaIndex (1,7,8),true,(73503/500000)⟩, ⟨areaIndex (1,5,7),true,(25013/100000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 29,[12, 540, 528],⟨areaIndex (0,1,3),true,(322357/1000000)⟩⟩, .regular ⟨.polynomial 30,[538, 3, 507],⟨areaIndex (0,4,5),true,(78541/250000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 536, 504],⟨areaIndex (0,5,9),true,(532133/1000000)⟩⟩, .regular ⟨.polynomial 59,[42, 8, 509],⟨areaIndex (1,4,5),true,(367033/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 8, 510],⟨areaIndex (2,4,5),true,(183827/500000)⟩⟩, .regular ⟨.polynomial 32,[523, 18, 47],⟨areaIndex (2,4,9),true,(312659/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 19, 506],⟨areaIndex (2,8,9),true,(80501/250000)⟩⟩, .regular ⟨.polynomial 35,[516, 22, 510],⟨areaIndex (3,5,7),true,(315027/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[514, 27, 511],⟨areaIndex (4,5,7),true,(284271/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 5, 552, 42, 496],⟨areaIndex (0,1,4),true,(76577/500000)⟩⟩,
   .regular ⟨.polynomial 38,[556, 10, 33, 59, 506],⟨areaIndex (1,2,5),true,(117589/1000000)⟩⟩, .regular ⟨.polynomial 39,[0, 531, 542, 11, 36],⟨areaIndex (1,2,3),true,(5543/50000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(5543/50000)⟩, ⟨areaIndex (1,2,5),true,(117589/1000000)⟩, ⟨areaIndex (0,1,4),true,(76577/500000)⟩,
   ⟨areaIndex (4,5,7),true,(284271/1000000)⟩, ⟨areaIndex (3,5,7),true,(315027/1000000)⟩, ⟨areaIndex (2,8,9),true,(80501/250000)⟩,
   ⟨areaIndex (2,4,9),true,(312659/1000000)⟩, ⟨areaIndex (2,4,5),true,(183827/500000)⟩, ⟨areaIndex (1,4,5),true,(367033/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(532133/1000000)⟩, ⟨areaIndex (0,4,5),true,(78541/250000)⟩, ⟨areaIndex (0,1,3),true,(322357/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 40,[0, 4, 540, 12, 499],⟨areaIndex (2,3,7),true,(25413/250000)⟩⟩, .regular ⟨.polynomial 41,[11, 514, 10, 519, 37],⟨areaIndex (0,5,8),true,(128213/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 517, 25, 523, 23],⟨areaIndex (1,5,8),true,(151271/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 518, 58, 524, 24],⟨areaIndex (2,5,8),true,(133197/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[39, 544, 59, 15, 22, 4, 503],⟨areaIndex (0,2,7),true,(61977/500000)⟩⟩, .regular ⟨.polynomial 7,[12, 545, 8, 5, 535, 18, 505],⟨areaIndex (2,5,7),true,(34229/200000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 538, 520, 49, 45, 5, 470],⟨areaIndex (4,7,9),true,(97669/1000000)⟩⟩, .regular ⟨.polynomial 55,[528, 13, 520, 50, 47, 57, 40],⟨areaIndex (3,8,9),true,(163283/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 11, 21, 538, 9, 56, 472],⟨areaIndex (1,4,7),true,(64511/500000)⟩⟩, .regular ⟨.polynomial 14,[20, 527, 22, 558, 564, 533, 514],⟨areaIndex (1,4,8),true,(24561/200000)⟩⟩,
   .regular ⟨.polynomial 47,[57, 528, 22, 559, 45, 534, 515],⟨areaIndex (2,4,8),true,(141521/1000000)⟩⟩, .regular ⟨.polynomial 48,[51, 560, 20, 535, 562, 529, 516],⟨areaIndex (4,8,9),true,(61283/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(61283/500000)⟩, ⟨areaIndex (2,4,8),true,(141521/1000000)⟩, ⟨areaIndex (1,4,8),true,(24561/200000)⟩,
   ⟨areaIndex (1,4,7),true,(64511/500000)⟩, ⟨areaIndex (3,8,9),true,(163283/1000000)⟩, ⟨areaIndex (4,7,9),true,(97669/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(34229/200000)⟩, ⟨areaIndex (0,2,7),true,(61977/500000)⟩, ⟨areaIndex (2,5,8),true,(133197/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(151271/1000000)⟩, ⟨areaIndex (0,5,8),true,(128213/1000000)⟩, ⟨areaIndex (2,3,7),true,(25413/250000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 56,[55, 526, 542, 52, 11, 51, 49],⟨areaIndex (3,4,7),true,(136777/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 565, 12],⟨areaIndex (0,2,3),true,(159303/500000)⟩⟩,
   .regular ⟨.polynomial 49,[563, 12, 532],⟨areaIndex (0,4,5),true,(314213/1000000)⟩⟩, .regular ⟨.polynomial 18,[555, 6, 2],⟨areaIndex (1,3,4),true,(358799/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 13, 534],⟨areaIndex (1,4,5),true,(91769/250000)⟩⟩, .regular ⟨.polynomial 50,[16, 547, 4],⟨areaIndex (2,3,4),true,(331429/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 14, 536],⟨areaIndex (2,4,5),true,(183859/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 44, 533],⟨areaIndex (2,5,9),true,(193113/500000)⟩⟩,
   .regular ⟨.polynomial 21,[541, 12, 533],⟨areaIndex (3,5,9),true,(349283/1000000)⟩⟩, .regular ⟨.polynomial 51,[539, 9, 534],⟨areaIndex (4,5,9),true,(154283/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(316141/500000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(345717/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(345717/500000)⟩, ⟨areaIndex (2,4,9),false,(316141/500000)⟩, ⟨areaIndex (4,5,9),true,(154283/500000)⟩,
   ⟨areaIndex (3,5,9),true,(349283/1000000)⟩, ⟨areaIndex (2,5,9),true,(193113/500000)⟩, ⟨areaIndex (2,4,5),true,(183859/500000)⟩,
   ⟨areaIndex (2,3,4),true,(331429/1000000)⟩, ⟨areaIndex (1,4,5),true,(91769/250000)⟩, ⟨areaIndex (1,3,4),true,(358799/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(314213/1000000)⟩, ⟨areaIndex (0,2,3),true,(159303/500000)⟩, ⟨areaIndex (3,4,7),true,(136777/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(306887/500000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (0,2,5),true,(314213/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8],⟨areaIndex (2,4,5),false,(668571/1000000)⟩⟩, .regular ⟨.polynomial 52,[8],⟨areaIndex (2,3,4),false,(316141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[536, 27, 580, 23, 577, 17, 552],⟨areaIndex (4,7,8),true,(98277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[533, 547, 27, 578, 40, 13, 42],⟨areaIndex (1,3,8),true,(383043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[534, 548, 28, 579, 16, 12, 42],⟨areaIndex (2,3,8),true,(74097/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[535, 549, 29, 580, 26, 561, 25],⟨areaIndex (2,7,8),true,(53473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[536, 550, 30, 581, 584, 19, 36],⟨areaIndex (3,7,8),true,(16137/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[535, 547, 579, 51, 591, 34, 576],⟨areaIndex (1,2,7),true,(47799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[53, 1, 56, 574, 577, 566, 39],⟨areaIndex (2,7,9),true,(7631/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 22, 565, 34, 593, 46, 37],⟨areaIndex (0,1,7),true,(68203/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(68203/500000)⟩, ⟨areaIndex (2,7,9),true,(7631/62500)⟩, ⟨areaIndex (1,2,7),true,(47799/500000)⟩,
   ⟨areaIndex (3,7,8),true,(16137/125000)⟩, ⟨areaIndex (2,7,8),true,(53473/500000)⟩, ⟨areaIndex (2,3,8),true,(74097/200000)⟩,
   ⟨areaIndex (1,3,8),true,(383043/1000000)⟩, ⟨areaIndex (4,7,8),true,(98277/1000000)⟩, ⟨areaIndex (2,3,4),false,(316141/500000)⟩,
   ⟨areaIndex (2,4,5),false,(668571/1000000)⟩, ⟨areaIndex (0,2,5),true,(314213/1000000)⟩, ⟨areaIndex (4,5,9),false,(306887/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 23, 566, 35, 37, 49, 19],⟨areaIndex (1,5,7),true,(50051/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 24, 567, 36, 52, 7, 27],⟨areaIndex (1,7,8),true,(147077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 25, 568, 37, 502, 564],⟨areaIndex (3,5,7),false,(612823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[503, 560, 35, 8, 39, 538],⟨areaIndex (1,3,8),false,(146373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[17, 33, 5, 570, 14, 25, 49],⟨areaIndex (0,5,7),true,(173133/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[2, 556, 8, 562, 546, 593],⟨areaIndex (0,3,8),false,(598891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[3, 557, 9, 563, 24, 15, 572],⟨areaIndex (2,4,8),false,(401241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 558, 10, 564, 55, 37],⟨areaIndex (2,5,8),true,(133229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[19, 557, 32, 562, 29, 53],⟨areaIndex (0,5,8),true,(128239/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 560],⟨areaIndex (1,3,5),true,(746927/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 561],⟨areaIndex (2,3,5),true,(176699/250000)⟩⟩, .regular ⟨.polynomial 29,[11, 599, 587],⟨areaIndex (0,1,3),true,(161203/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(161203/500000)⟩, ⟨areaIndex (2,3,5),true,(176699/250000)⟩, ⟨areaIndex (1,3,5),true,(746927/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(128239/1000000)⟩, ⟨areaIndex (2,5,8),true,(133229/1000000)⟩, ⟨areaIndex (2,4,8),false,(401241/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(598891/1000000)⟩, ⟨areaIndex (0,5,7),true,(173133/500000)⟩, ⟨areaIndex (1,3,8),false,(146373/200000)⟩,
   ⟨areaIndex (3,5,7),false,(612823/1000000)⟩, ⟨areaIndex (1,7,8),true,(147077/1000000)⟩, ⟨areaIndex (1,5,7),true,(50051/200000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 30,[597, 3, 566],⟨areaIndex (0,4,5),true,(314239/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 595, 563],⟨areaIndex (0,5,9),true,(266133/500000)⟩⟩,
   .regular ⟨.polynomial 58,[39, 6, 568],⟨areaIndex (2,4,5),true,(1471/4000)⟩⟩, .regular ⟨.polynomial 32,[581, 16, 44],⟨areaIndex (2,4,9),true,(62553/200000)⟩⟩,
   .regular ⟨.polynomial 33,[46, 17, 566],⟨areaIndex (2,5,9),true,(386241/1000000)⟩⟩, .regular ⟨.polynomial 34,[21, 18, 565],⟨areaIndex (2,8,9),true,(161021/500000)⟩⟩,
   .regular ⟨.polynomial 35,[575, 21, 569],⟨areaIndex (3,5,7),true,(39387/125000)⟩⟩, .regular ⟨.polynomial 37,[573, 26, 570],⟨areaIndex (4,5,7),true,(284277/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[614, 9, 30, 56, 564],⟨areaIndex (1,2,5),true,(58811/500000)⟩⟩, .regular ⟨.polynomial 1,[615, 5, 611, 600, 563],⟨areaIndex (1,2,4),true,(110457/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 590, 601, 11, 34],⟨areaIndex (1,2,3),true,(55443/500000)⟩⟩, .regular ⟨.polynomial 40,[0, 4, 599, 12, 558],⟨areaIndex (2,3,7),true,(101671/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(101671/1000000)⟩, ⟨areaIndex (1,2,3),true,(55443/500000)⟩, ⟨areaIndex (1,2,4),true,(110457/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(58811/500000)⟩, ⟨areaIndex (4,5,7),true,(284277/1000000)⟩, ⟨areaIndex (3,5,7),true,(39387/125000)⟩,
   ⟨areaIndex (2,8,9),true,(161021/500000)⟩, ⟨areaIndex (2,5,9),true,(386241/1000000)⟩, ⟨areaIndex (2,4,9),true,(62553/200000)⟩,
   ⟨areaIndex (2,4,5),true,(1471/4000)⟩, ⟨areaIndex (0,5,9),true,(266133/500000)⟩, ⟨areaIndex (0,4,5),true,(314239/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 61,[614, 586, 11, 42, 33],⟨areaIndex (0,3,4),true,(51637/250000)⟩⟩, .regular ⟨.polynomial 3,[615, 5, 12, 591, 34],⟨areaIndex (0,4,7),true,(198907/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 575, 12, 580, 37],⟨areaIndex (0,5,8),true,(128263/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 578, 26, 584, 24],⟨areaIndex (1,5,8),true,(151329/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 579, 58, 585, 25],⟨areaIndex (2,5,8),true,(133233/1000000)⟩⟩, .regular ⟨.polynomial 44,[39, 605, 59, 17, 24, 6, 564],⟨areaIndex (0,2,7),true,(24803/200000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 606, 10, 7, 596, 20, 566],⟨areaIndex (2,5,7),true,(6847/40000)⟩⟩, .regular ⟨.polynomial 45,[46, 33, 14, 607, 599, 30, 531],⟨areaIndex (1,7,9),true,(51039/500000)⟩⟩,
   .regular ⟨.polynomial 54,[12, 600, 582, 50, 46, 8, 532],⟨areaIndex (4,7,9),true,(2443/25000)⟩⟩, .regular ⟨.polynomial 55,[590, 17, 582, 51, 48, 58, 42],⟨areaIndex (3,8,9),true,(20443/125000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 14, 24, 600, 13, 57, 534],⟨areaIndex (1,4,7),true,(64539/500000)⟩⟩, .regular ⟨.polynomial 14,[23, 589, 25, 620, 626, 595, 576],⟨areaIndex (1,4,8),true,(61409/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(61409/500000)⟩, ⟨areaIndex (1,4,7),true,(64539/500000)⟩, ⟨areaIndex (3,8,9),true,(20443/125000)⟩,
   ⟨areaIndex (4,7,9),true,(2443/25000)⟩, ⟨areaIndex (1,7,9),true,(51039/500000)⟩, ⟨areaIndex (2,5,7),true,(6847/40000)⟩,
   ⟨areaIndex (0,2,7),true,(24803/200000)⟩, ⟨areaIndex (2,5,8),true,(133233/1000000)⟩, ⟨areaIndex (1,5,8),true,(151329/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(128263/1000000)⟩, ⟨areaIndex (0,4,7),true,(198907/1000000)⟩, ⟨areaIndex (0,3,4),true,(51637/250000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 47,[577, 29, 58, 590, 46, 596, 25],⟨areaIndex (0,4,8),false,(416379/1000000)⟩⟩, .regular ⟨.polynomial 47,[59, 591, 26, 622, 47, 597, 578],⟨areaIndex (2,4,8),true,(2831/20000)⟩⟩,
   .regular ⟨.polynomial 48,[53, 623, 24, 598, 625, 592, 579],⟨areaIndex (4,8,9),true,(122629/1000000)⟩⟩, .regular ⟨.polynomial 56,[57, 589, 605, 54, 15, 53, 51],⟨areaIndex (3,4,7),true,(13693/100000)⟩⟩,
   .regular ⟨.polynomial 62,[630, 591, 27, 44, 50, 47, 49],⟨areaIndex (0,7,8),true,(73613/500000)⟩⟩, .regular ⟨.polynomial 49,[626, 14, 595],⟨areaIndex (0,4,5),true,(314263/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 624, 9],⟨areaIndex (0,4,9),true,(389627/1000000)⟩⟩, .regular ⟨.polynomial 64,[2, 625, 591],⟨areaIndex (0,8,9),true,(166613/500000)⟩⟩,
   .regular ⟨.polynomial 18,[620, 9, 4],⟨areaIndex (1,3,4),true,(11219/31250)⟩⟩, .regular ⟨.polynomial 65,[580, 621, 26],⟨areaIndex (1,5,7),false,(23283/40000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 18, 600],⟨areaIndex (1,4,5),true,(367147/1000000)⟩⟩, .regular ⟨.polynomial 66,[46, 15, 597],⟨areaIndex (1,5,9),true,(445333/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(445333/1000000)⟩, ⟨areaIndex (1,4,5),true,(367147/1000000)⟩, ⟨areaIndex (1,5,7),false,(23283/40000)⟩,
   ⟨areaIndex (1,3,4),true,(11219/31250)⟩, ⟨areaIndex (0,8,9),true,(166613/500000)⟩, ⟨areaIndex (0,4,9),true,(389627/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(314263/1000000)⟩, ⟨areaIndex (0,7,8),true,(73613/500000)⟩, ⟨areaIndex (3,4,7),true,(13693/100000)⟩,
   ⟨areaIndex (4,8,9),true,(122629/1000000)⟩, ⟨areaIndex (2,4,8),true,(2831/20000)⟩, ⟨areaIndex (0,4,8),false,(416379/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 50,[24, 614, 8],⟨areaIndex (2,3,4),true,(331601/1000000)⟩⟩, .regular ⟨.polynomial 57,[11, 20, 603],⟨areaIndex (2,4,5),true,(367783/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[616, 51, 17],⟨areaIndex (2,4,9),true,(19551/62500)⟩⟩, .regular ⟨.polynomial 20,[20, 52, 601],⟨areaIndex (2,5,9),true,(386271/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[609, 18, 601],⟨areaIndex (3,5,9),true,(43693/125000)⟩⟩, .regular ⟨.polynomial 51,[607, 14, 602],⟨areaIndex (4,5,9),true,(308629/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[42],⟨areaIndex (0,3,4),false,(338797/500000)⟩⟩, .regular ⟨.polynomial 69,[10],⟨areaIndex (0,1,4),false,(20031/31250)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (2,4,9),false,(632217/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,5,9),false,(691371/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (4,5,9),false,(613729/1000000)⟩⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (0,2,5),true,(314263/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(314263/1000000)⟩, ⟨areaIndex (4,5,9),false,(613729/1000000)⟩, ⟨areaIndex (2,5,9),false,(691371/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(632217/1000000)⟩, ⟨areaIndex (0,1,4),false,(20031/31250)⟩, ⟨areaIndex (0,3,4),false,(338797/500000)⟩,
   ⟨areaIndex (4,5,9),true,(308629/1000000)⟩, ⟨areaIndex (3,5,9),true,(43693/125000)⟩, ⟨areaIndex (2,5,9),true,(386271/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(19551/62500)⟩, ⟨areaIndex (2,4,5),true,(367783/1000000)⟩, ⟨areaIndex (2,3,4),true,(331601/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 26,[49],⟨areaIndex (3,4,5),false,(73301/250000)⟩⟩, .regular ⟨.polynomial 52,[12],⟨areaIndex (2,4,5),false,(668399/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12],⟨areaIndex (2,3,4),false,(632217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[607, 39, 651, 33, 648, 25, 623],⟨areaIndex (4,7,8),true,(2457/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[604, 618, 37, 649, 52, 19, 54],⟨areaIndex (1,3,8),true,(613/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[605, 619, 38, 650, 653, 25, 46],⟨areaIndex (3,7,8),true,(25827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[601, 47, 65, 642, 10, 11, 24],⟨areaIndex (0,4,7),false,(143197/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[602, 48, 66, 643, 613, 608],⟨areaIndex (0,5,7),false,(682599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,8, false⟩,[603, 49, 67, 644, 613, 62, 41],⟨areaIndex (0,7,8),false,(32021/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,5, false⟩,[604, 626, 41, 4, 615, 610],⟨areaIndex (0,5,8),false,(505683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[66, 4, 68, 646, 649, 638, 52],⟨areaIndex (2,7,9),true,(15263/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 31, 637, 47, 50, 61, 24],⟨areaIndex (1,5,7),true,(250321/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(250321/1000000)⟩, ⟨areaIndex (2,7,9),true,(15263/125000)⟩, ⟨areaIndex (0,5,8),false,(505683/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(32021/62500)⟩, ⟨areaIndex (0,5,7),false,(682599/1000000)⟩, ⟨areaIndex (0,4,7),false,(143197/250000)⟩,
   ⟨areaIndex (3,7,8),true,(25827/200000)⟩, ⟨areaIndex (1,3,8),true,(613/1600)⟩, ⟨areaIndex (4,7,8),true,(2457/25000)⟩,
   ⟨areaIndex (2,3,4),false,(632217/1000000)⟩, ⟨areaIndex (2,4,5),false,(668399/1000000)⟩, ⟨areaIndex (3,4,5),false,(73301/250000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[9, 32, 638, 48, 9],⟨areaIndex (3,4,7),false,(218773/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 33, 639, 49, 573, 635],⟨areaIndex (3,5,7),false,(612763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 34, 640, 50, 12, 13],⟨areaIndex (4,5,7),false,(252859/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[13, 629, 46, 37, 13],⟨areaIndex (2,5,8),false,(433849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 43, 5, 642, 16, 34, 62],⟨areaIndex (0,5,7),true,(346331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 628, 11, 634, 67, 5],⟨areaIndex (1,5,8),true,(151353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[4, 629, 12, 635, 29, 16, 644],⟨areaIndex (2,4,8),false,(401069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[4, 630, 15, 633, 641, 5],⟨areaIndex (3,5,8),false,(363893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,7, false⟩,[5, 631, 16, 634, 5],⟨areaIndex (4,7,8),false,(159859/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(159859/500000)⟩, ⟨areaIndex (3,5,8),false,(363893/1000000)⟩, ⟨areaIndex (2,4,8),false,(401069/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(151353/1000000)⟩, ⟨areaIndex (0,5,7),true,(346331/1000000)⟩, ⟨areaIndex (2,5,8),false,(433849/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(252859/500000)⟩, ⟨areaIndex (3,5,7),false,(612763/1000000)⟩, ⟨areaIndex (3,4,7),false,(218773/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(161203/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),false,(437493825719/500000000000)⟩, ⟨areaIndex (0,3,4),true,(51637/250000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(314263/1000000)⟩, ⟨areaIndex (0,4,7),true,(198907/1000000)⟩, ⟨areaIndex (0,4,7),false,(143197/250000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(416379/1000000)⟩, ⟨areaIndex (0,4,9),true,(389627/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(346331/1000000)⟩, ⟨areaIndex (0,5,7),false,(682599/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(505683/1000000)⟩, ⟨areaIndex (0,5,9),true,(266133/500000)⟩, ⟨areaIndex (0,7,8),true,(73613/500000)⟩,
   ⟨areaIndex (0,7,8),false,(32021/62500)⟩, ⟨areaIndex (0,8,9),true,(166613/500000)⟩, ⟨areaIndex (1,2,3),true,(55443/500000)⟩,
   ⟨areaIndex (1,2,4),true,(110457/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,5),true,(58811/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(746927/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(61409/500000)⟩, ⟨areaIndex (1,5,7),true,(250321/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(23283/40000)⟩, ⟨areaIndex (1,5,8),true,(151353/1000000)⟩, ⟨areaIndex (1,5,9),true,(445333/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(331601/1000000)⟩, ⟨areaIndex (2,3,4),false,(632217/1000000)⟩, ⟨areaIndex (2,3,5),true,(176699/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(101671/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(367783/1000000)⟩, ⟨areaIndex (2,4,5),false,(668399/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(2831/20000)⟩, ⟨areaIndex (2,4,8),false,(401069/1000000)⟩, ⟨areaIndex (2,4,9),true,(19551/62500)⟩,
   ⟨areaIndex (2,4,9),false,(632217/1000000)⟩, ⟨areaIndex (2,5,8),false,(433849/1000000)⟩, ⟨areaIndex (2,5,9),true,(386271/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(691371/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(73301/250000)⟩,
   ⟨areaIndex (3,4,7),true,(13693/100000)⟩, ⟨areaIndex (3,4,7),false,(218773/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(39387/125000)⟩, ⟨areaIndex (3,5,7),false,(612763/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),false,(363893/1000000)⟩, ⟨areaIndex (3,5,9),true,(43693/125000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(20443/125000)⟩, ⟨areaIndex (3,8,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(308629/1000000)⟩, ⟨areaIndex (4,5,9),false,(613729/1000000)⟩, ⟨areaIndex (4,7,8),true,(2457/25000)⟩,
   ⟨areaIndex (4,7,8),false,(159859/500000)⟩, ⟨areaIndex (4,8,9),true,(122629/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmpmStage2
