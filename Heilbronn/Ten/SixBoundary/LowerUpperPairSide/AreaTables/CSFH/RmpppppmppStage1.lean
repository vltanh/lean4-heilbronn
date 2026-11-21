module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(64867/100000)), ((21139/200000),(589857/1000000)), ((702313/1000000),(881577/1000000)), ((70537/125000),(907/1000)), ((702313/1000000),(881577/1000000)), ((70537/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((144799/500000),(687927/1000000)), ((53603/250000),(654977/1000000)), ((21133/200000),(537169/1000000)), ((447073/1000000),(223627/250000)), ((844189/1000000),(1)), ((119863/1000000),(18581/31250))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(173139078069/250000000000)⟩, ⟨areaIndex (2,5,9),false,(22352396603/31250000000)⟩, ⟨areaIndex (2,4,9),false,(297687/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(234320452119/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(934684891/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(297687/1000000)⟩, ⟨areaIndex (1,8,9),false,(7999808147/10000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(305345158793/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(1947717531/2500000000)⟩, ⟨areaIndex (0,1,3),false,(80104775881/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(702313/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(14057/125000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(12359221359/100000000000)⟩, ⟨areaIndex (0,2,4),true,(702313/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (173139078069/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (22352396603/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (297687/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (234320452119/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (934684891/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (297687/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (7999808147/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (305345158793/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1947717531/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (80104775881/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (702313/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (14057/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (12359221359/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (702313/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 2 3 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 4 2 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 2 5 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 0 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 1 3 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 8 1 4 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 2 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 2 3 4 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (3,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (0,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,4,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,5,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 1 7 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 9 2 3 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,1,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,5,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .six 7 8 0 2 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,7,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 40, 20],⟨areaIndex (1,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 32, 21],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 53, 59, 57, 15],⟨areaIndex (0,2,5),true,(117139/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 45, 60, 49, 16],⟨areaIndex (1,2,5),true,(96267/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 36, 59, 48, 15],⟨areaIndex (1,2,4),true,(24223/200000)⟩⟩, .regular ⟨.polynomial 5,[60, 36, 2, 38, 8],⟨areaIndex (0,2,8),true,(2779/25000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 35, 0, 40, 4],⟨areaIndex (0,2,7),true,(54381/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 43, 51, 44, 8],⟨areaIndex (1,2,3),true,(411/4000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 38, 44, 43, 13],⟨areaIndex (2,4,9),true,(26307/250000)⟩⟩, .regular ⟨.polynomial 9,[44, 38, 43, 40, 7],⟨areaIndex (2,5,7),true,(53167/500000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 34, 46, 37, 16],⟨areaIndex (3,5,9),true,(49173/200000)⟩⟩, .regular ⟨.polynomial 11,[6, 32, 52, 46, 19],⟨areaIndex (2,4,7),true,(112419/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(112419/1000000)⟩, ⟨areaIndex (3,5,9),true,(49173/200000)⟩, ⟨areaIndex (2,5,7),true,(53167/500000)⟩,
   ⟨areaIndex (2,4,9),true,(26307/250000)⟩, ⟨areaIndex (1,2,3),true,(411/4000)⟩, ⟨areaIndex (0,2,7),true,(54381/500000)⟩,
   ⟨areaIndex (0,2,8),true,(2779/25000)⟩, ⟨areaIndex (1,2,4),true,(24223/200000)⟩, ⟨areaIndex (1,2,5),true,(96267/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(117139/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[8, 33, 54, 2, 15],⟨areaIndex (1,5,7),true,(4567/40000)⟩⟩, .regular ⟨.polynomial 13,[55, 30, 0, 33, 13],⟨areaIndex (1,5,8),true,(4341/40000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 31, 4, 34, 14],⟨areaIndex (2,5,8),true,(108589/1000000)⟩⟩, .regular ⟨.polynomial 15,[52, 56, 38, 10, 5, 58, 23],⟨areaIndex (2,3,7),true,(64549/500000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 11, 46, 59, 52, 58, 21],⟨areaIndex (1,4,9),true,(144357/1000000)⟩⟩, .regular ⟨.polynomial 17,[34, 12, 46, 59, 2, 58, 16],⟨areaIndex (2,5,7),true,(123501/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[72, 0, 44, 15, 71, 53, 23],⟨areaIndex (0,4,7),true,(12233/125000)⟩⟩, .regular ⟨.polynomial 19,[62, 1, 45, 15, 60, 56, 22],⟨areaIndex (1,3,7),true,(51879/500000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 49, 41, 65, 61, 5, 18],⟨areaIndex (1,5,7),true,(14461/100000)⟩⟩, .regular ⟨.polynomial 21,[16, 38, 63, 50, 17, 40, 24],⟨areaIndex (1,7,8),true,(6009/62500)⟩⟩,
   .regular ⟨.polynomial 22,[60, 37, 46, 51, 58, 41, 24],⟨areaIndex (3,7,8),true,(1486/15625)⟩⟩, .regular ⟨.polynomial 23,[79, 76, 3],⟨areaIndex (0,1,3),true,(144879/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(144879/500000)⟩, ⟨areaIndex (3,7,8),true,(1486/15625)⟩, ⟨areaIndex (1,7,8),true,(6009/62500)⟩,
   ⟨areaIndex (1,5,7),true,(14461/100000)⟩, ⟨areaIndex (1,3,7),true,(51879/500000)⟩, ⟨areaIndex (0,4,7),true,(12233/125000)⟩,
   ⟨areaIndex (2,5,7),true,(123501/1000000)⟩, ⟨areaIndex (1,4,9),true,(144357/1000000)⟩, ⟨areaIndex (2,3,7),true,(64549/500000)⟩,
   ⟨areaIndex (2,5,8),true,(108589/1000000)⟩, ⟨areaIndex (1,5,8),true,(4341/40000)⟩, ⟨areaIndex (1,5,7),true,(4567/40000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[32, 10, 44],⟨areaIndex (1,4,8),false,(170013/250000)⟩⟩, .regular ⟨.polynomial 25,[66, 3, 44],⟨areaIndex (1,4,8),true,(8817/31250)⟩⟩,
   .regular ⟨.polynomial 26,[10, 55, 3],⟨areaIndex (2,3,8),true,(158601/500000)⟩⟩, .regular ⟨.polynomial 27,[49, 4, 44],⟨areaIndex (3,5,7),true,(17569/62500)⟩⟩,
   .regular ⟨.polynomial 28,[20],⟨areaIndex (1,2,5),true,(411/4000)⟩⟩, .regular ⟨.polynomial 29,[80],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 30,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[68],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[46, 12, 85, 88, 82, 6, 57],⟨areaIndex (4,7,8),true,(114959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[45, 21, 14, 26, 85, 69, 57],⟨areaIndex (3,7,9),true,(58359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[44, 54, 83, 84, 87, 60, 6],⟨areaIndex (3,7,8),true,(57773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[44, 53, 82, 16, 93, 30, 79],⟨areaIndex (1,2,7),true,(9597/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(9597/100000)⟩, ⟨areaIndex (3,7,8),true,(57773/500000)⟩, ⟨areaIndex (3,7,9),true,(58359/500000)⟩,
   ⟨areaIndex (4,7,8),true,(114959/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(411/4000)⟩, ⟨areaIndex (3,5,7),true,(17569/62500)⟩,
   ⟨areaIndex (2,3,8),true,(158601/500000)⟩, ⟨areaIndex (1,4,8),true,(8817/31250)⟩, ⟨areaIndex (1,4,8),false,(170013/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[44, 57, 15, 77, 28, 74, 73],⟨areaIndex (2,3,7),true,(167693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[12, 4, 15, 78, 81, 28, 65],⟨areaIndex (2,7,9),true,(24033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[45, 53, 77, 16, 81, 63, 62],⟨areaIndex (3,4,7),true,(99109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[8, 11, 21, 2, 8],⟨areaIndex (3,5,7),false,(307903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[9, 12, 22, 3, 43, 8],⟨areaIndex (4,5,7),false,(160053/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 63, 26, 14, 99, 17, 98],⟨areaIndex (0,1,8),true,(29139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[11, 64, 27, 15, 37, 85, 50],⟨areaIndex (1,4,8),false,(327897/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 65, 28, 16, 12],⟨areaIndex (2,3,8),false,(705411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 66, 29, 17, 82, 47],⟨areaIndex (2,4,8),false,(671461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[14, 67, 30, 18, 49, 46],⟨areaIndex (2,8,9),false,(292177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 11, 75, 9, 104, 22, 4],⟨areaIndex (0,1,7),true,(6227/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[50, 68, 29, 35, 102, 17],⟨areaIndex (0,2,7),true,(26793/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(26793/200000)⟩, ⟨areaIndex (0,1,7),true,(6227/50000)⟩, ⟨areaIndex (2,8,9),false,(292177/500000)⟩,
   ⟨areaIndex (2,4,8),false,(671461/1000000)⟩, ⟨areaIndex (2,3,8),false,(705411/1000000)⟩, ⟨areaIndex (1,4,8),false,(327897/500000)⟩,
   ⟨areaIndex (0,1,8),true,(29139/250000)⟩, ⟨areaIndex (4,5,7),false,(160053/250000)⟩, ⟨areaIndex (3,5,7),false,(307903/500000)⟩,
   ⟨areaIndex (3,4,7),true,(99109/1000000)⟩, ⟨areaIndex (2,7,9),true,(24033/200000)⟩, ⟨areaIndex (2,3,7),true,(167693/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 15, 77, 36, 19, 90, 34],⟨areaIndex (1,5,7),true,(185607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 64, 11, 78, 19, 98, 97],⟨areaIndex (0,5,7),true,(152203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[4, 65, 12, 79, 45, 7, 33],⟨areaIndex (1,4,7),false,(80961/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[5, 66, 13, 80, 6, 42],⟨areaIndex (2,4,7),false,(110247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[12, 69, 17, 74, 95, 60, 1],⟨areaIndex (1,4,8),false,(81807/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[13, 70, 18, 75, 91, 56, 1],⟨areaIndex (2,4,8),false,(664017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 71, 21, 74, 109, 24, 6],⟨areaIndex (0,2,8),true,(30321/125000)⟩⟩, .regular ⟨.polynomial 31,[33, 72],⟨areaIndex (1,4,5),true,(347997/500000)⟩⟩,
   .regular ⟨.polynomial 32,[109, 103, 22],⟨areaIndex (0,3,9),true,(151359/500000)⟩⟩, .regular ⟨.polynomial 33,[7, 104, 73],⟨areaIndex (0,5,9),true,(338203/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[66, 99, 9],⟨areaIndex (4,5,7),false,(60297/100000)⟩⟩, .regular ⟨.polynomial 35,[22, 88, 24],⟨areaIndex (2,3,8),true,(376239/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(376239/1000000)⟩, ⟨areaIndex (4,5,7),false,(60297/100000)⟩, ⟨areaIndex (0,5,9),true,(338203/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(151359/500000)⟩, ⟨areaIndex (1,4,5),true,(347997/500000)⟩, ⟨areaIndex (0,2,8),true,(30321/125000)⟩,
   ⟨areaIndex (2,4,8),false,(664017/1000000)⟩, ⟨areaIndex (1,4,8),false,(81807/125000)⟩, ⟨areaIndex (2,4,7),false,(110247/250000)⟩,
   ⟨areaIndex (1,4,7),false,(80961/200000)⟩, ⟨areaIndex (0,5,7),true,(152203/1000000)⟩, ⟨areaIndex (1,5,7),true,(185607/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[42, 22, 76],⟨areaIndex (2,5,9),true,(168333/500000)⟩⟩, .regular ⟨.polynomial 37,[90, 23, 76],⟨areaIndex (2,8,9),true,(61233/200000)⟩⟩,
   .regular ⟨.polynomial 38,[84, 27, 79],⟨areaIndex (3,5,7),true,(150773/500000)⟩⟩, .regular ⟨.polynomial 39,[83, 30, 80],⟨areaIndex (4,5,7),true,(300959/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[122, 99, 34, 59, 76],⟨areaIndex (1,2,5),true,(112419/1000000)⟩⟩, .regular ⟨.polynomial 4,[123, 56, 120, 109, 76],⟨areaIndex (1,2,4),true,(122977/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[121, 95, 11, 54, 12],⟨areaIndex (0,2,7),true,(13943/100000)⟩⟩, .regular ⟨.polynomial 7,[2, 103, 111, 104, 68],⟨areaIndex (1,2,3),true,(2097/20000)⟩⟩,
   .regular ⟨.polynomial 8,[106, 7, 104, 103, 37],⟨areaIndex (2,4,9),true,(115969/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 5, 110, 104, 77],⟨areaIndex (2,4,7),true,(116071/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 87, 21, 90, 11],⟨areaIndex (1,5,8),true,(5439/40000)⟩⟩, .regular ⟨.polynomial 14,[106, 88, 53, 91, 12],⟨areaIndex (2,5,8),true,(12737/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12737/100000)⟩, ⟨areaIndex (1,5,8),true,(5439/40000)⟩, ⟨areaIndex (2,4,7),true,(116071/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(115969/1000000)⟩, ⟨areaIndex (1,2,3),true,(2097/20000)⟩, ⟨areaIndex (0,2,7),true,(13943/100000)⟩,
   ⟨areaIndex (1,2,4),true,(122977/1000000)⟩, ⟨areaIndex (1,2,5),true,(112419/1000000)⟩, ⟨areaIndex (4,5,7),true,(300959/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(150773/500000)⟩, ⟨areaIndex (2,8,9),true,(61233/200000)⟩, ⟨areaIndex (2,5,9),true,(168333/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[89, 6, 101, 16, 0, 113, 19],⟨areaIndex (2,5,7),true,(134477/1000000)⟩⟩, .regular ⟨.polynomial 41,[111, 24, 100, 37, 110, 114, 76],⟨areaIndex (1,3,7),true,(27067/250000)⟩⟩,
   .regular ⟨.polynomial 18,[128, 1, 35, 44, 127, 109, 43],⟨areaIndex (0,4,7),true,(120823/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 92, 19, 104, 10, 42, 78],⟨areaIndex (1,7,8),true,(20211/200000)⟩⟩,
   .regular ⟨.polynomial 42,[114, 92, 103, 38, 111, 42, 45],⟨areaIndex (4,7,9),true,(114841/1000000)⟩⟩, .regular ⟨.polynomial 43,[30, 2, 118],⟨areaIndex (0,1,4),true,(338363/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[86, 7, 98],⟨areaIndex (1,4,8),false,(326301/500000)⟩⟩, .regular ⟨.polynomial 25,[120, 3, 46],⟨areaIndex (1,4,8),true,(154507/500000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 109, 47],⟨areaIndex (2,4,8),true,(32403/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[95, 7, 134, 34, 131, 1, 106],⟨areaIndex (4,7,8),true,(59039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[94, 12, 7, 15, 25, 118, 106],⟨areaIndex (3,7,9),true,(30153/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[93, 103, 132, 133, 136, 44, 20],⟨areaIndex (3,7,8),true,(14841/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(14841/125000)⟩, ⟨areaIndex (3,7,9),true,(30153/250000)⟩, ⟨areaIndex (4,7,8),true,(59039/500000)⟩,
   ⟨areaIndex (2,4,8),true,(32403/100000)⟩, ⟨areaIndex (1,4,8),true,(154507/500000)⟩, ⟨areaIndex (1,4,8),false,(326301/500000)⟩,
   ⟨areaIndex (0,1,4),true,(338363/1000000)⟩, ⟨areaIndex (4,7,9),true,(114841/1000000)⟩, ⟨areaIndex (1,7,8),true,(20211/200000)⟩,
   ⟨areaIndex (0,4,7),true,(120823/1000000)⟩, ⟨areaIndex (1,3,7),true,(27067/250000)⟩, ⟨areaIndex (2,5,7),true,(134477/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[93, 7, 131, 9, 142, 18, 128],⟨areaIndex (1,2,7),true,(96167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[93, 21, 36, 126, 17, 123, 122],⟨areaIndex (2,3,7),true,(84929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[7, 4, 10, 127, 130, 17, 24],⟨areaIndex (2,7,9),true,(63467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[56, 109, 15, 27, 21, 130, 95],⟨areaIndex (1,4,8),false,(126867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[57, 110, 16, 28, 126, 91],⟨areaIndex (2,4,8),false,(325377/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[58, 111, 17, 29, 93, 90],⟨areaIndex (2,8,9),false,(114879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[93, 26, 17, 20, 145, 60],⟨areaIndex (0,2,7),true,(28773/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[94, 111, 19, 10, 149, 13, 148],⟨areaIndex (0,1,8),true,(128449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 10, 121, 22, 150, 14, 0],⟨areaIndex (0,1,7),true,(134387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[4, 11, 122, 23, 28, 37, 22],⟨areaIndex (1,5,7),true,(200019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 109, 7, 123, 64, 143, 36],⟨areaIndex (0,5,7),true,(32563/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[36, 112, 13, 115, 17, 152, 2],⟨areaIndex (0,1,8),true,(137227/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(137227/1000000)⟩, ⟨areaIndex (0,5,7),true,(32563/200000)⟩, ⟨areaIndex (1,5,7),true,(200019/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(134387/1000000)⟩, ⟨areaIndex (0,1,8),true,(128449/1000000)⟩, ⟨areaIndex (0,2,7),true,(28773/200000)⟩,
   ⟨areaIndex (2,8,9),false,(114879/200000)⟩, ⟨areaIndex (2,4,8),false,(325377/500000)⟩, ⟨areaIndex (1,4,8),false,(126867/200000)⟩,
   ⟨areaIndex (2,7,9),true,(63467/500000)⟩, ⟨areaIndex (2,3,7),true,(84929/500000)⟩, ⟨areaIndex (1,2,7),true,(96167/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[37, 113, 14, 116, 151, 66, 5],⟨areaIndex (0,2,8),true,(256461/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 114],⟨areaIndex (1,4,5),true,(140181/200000)⟩⟩,
   .regular ⟨.polynomial 32,[151, 145, 15],⟨areaIndex (0,3,9),true,(76653/250000)⟩⟩, .regular ⟨.polynomial 33,[4, 146, 115],⟨areaIndex (0,5,9),true,(69763/200000)⟩⟩,
   .regular ⟨.polynomial 34,[108, 141, 6],⟨areaIndex (4,5,7),false,(294279/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 130, 17],⟨areaIndex (2,3,8),true,(190793/500000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 15, 118],⟨areaIndex (2,5,9),true,(354411/1000000)⟩⟩, .regular ⟨.polynomial 37,[132, 16, 118],⟨areaIndex (2,8,9),true,(156467/500000)⟩⟩,
   .regular ⟨.polynomial 38,[126, 20, 121],⟨areaIndex (3,5,7),true,(38091/125000)⟩⟩, .regular ⟨.polynomial 39,[125, 23, 122],⟨areaIndex (4,5,7),true,(152039/500000)⟩⟩,
   .regular ⟨.polynomial 40,[164, 141, 76, 40, 118],⟨areaIndex (1,2,5),true,(7063/62500)⟩⟩, .regular ⟨.polynomial 4,[165, 38, 162, 151, 118],⟨areaIndex (1,2,4),true,(124613/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(124613/1000000)⟩, ⟨areaIndex (1,2,5),true,(7063/62500)⟩, ⟨areaIndex (4,5,7),true,(152039/500000)⟩,
   ⟨areaIndex (3,5,7),true,(38091/125000)⟩, ⟨areaIndex (2,8,9),true,(156467/500000)⟩, ⟨areaIndex (2,5,9),true,(354411/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(190793/500000)⟩, ⟨areaIndex (4,5,7),false,(294279/500000)⟩, ⟨areaIndex (0,5,9),true,(69763/200000)⟩,
   ⟨areaIndex (0,3,9),true,(76653/250000)⟩, ⟨areaIndex (1,4,5),true,(140181/200000)⟩, ⟨areaIndex (0,2,8),true,(256461/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[163, 137, 11, 38, 19],⟨areaIndex (0,2,7),true,(146111/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 145, 153, 146, 110],⟨areaIndex (1,2,3),true,(52463/500000)⟩⟩,
   .regular ⟨.polynomial 8,[148, 7, 146, 145, 79],⟨areaIndex (2,4,9),true,(59143/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 5, 152, 146, 119],⟨areaIndex (2,4,7),true,(117071/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 129, 18, 132, 11],⟨areaIndex (1,5,8),true,(142357/1000000)⟩⟩, .regular ⟨.polynomial 14,[148, 130, 40, 133, 12],⟨areaIndex (2,5,8),true,(132223/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[131, 6, 143, 16, 0, 155, 26],⟨areaIndex (2,5,7),true,(70207/500000)⟩⟩, .regular ⟨.polynomial 41,[153, 21, 142, 30, 152, 156, 118],⟨areaIndex (1,3,7),true,(4409/40000)⟩⟩,
   .regular ⟨.polynomial 18,[170, 1, 77, 86, 169, 151, 85],⟨areaIndex (0,4,7),true,(3801/31250)⟩⟩, .regular ⟨.polynomial 21,[9, 134, 19, 146, 10, 35, 120],⟨areaIndex (1,7,8),true,(51111/500000)⟩⟩,
   .regular ⟨.polynomial 42,[156, 134, 145, 31, 153, 35, 87],⟨areaIndex (4,7,9),true,(2371/20000)⟩⟩, .regular ⟨.polynomial 43,[26, 2, 160],⟨areaIndex (0,1,4),true,(349019/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(349019/1000000)⟩, ⟨areaIndex (4,7,9),true,(2371/20000)⟩, ⟨areaIndex (1,7,8),true,(51111/500000)⟩,
   ⟨areaIndex (0,4,7),true,(3801/31250)⟩, ⟨areaIndex (1,3,7),true,(4409/40000)⟩, ⟨areaIndex (2,5,7),true,(70207/500000)⟩,
   ⟨areaIndex (2,5,8),true,(132223/1000000)⟩, ⟨areaIndex (1,5,8),true,(142357/1000000)⟩, ⟨areaIndex (2,4,7),true,(117071/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(59143/500000)⟩, ⟨areaIndex (1,2,3),true,(52463/500000)⟩, ⟨areaIndex (0,2,7),true,(146111/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[161, 2, 38],⟨areaIndex (1,4,8),true,(3133/10000)⟩⟩, .regular ⟨.polynomial 45,[6, 34, 137],⟨areaIndex (2,5,9),true,(90087/250000)⟩⟩,
   .regular ⟨.polynomial 46,[0],⟨areaIndex (4,5,9),false,(159913/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[137, 7, 176, 30, 173, 2, 148],⟨areaIndex (4,7,8),true,(7411/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[136, 12, 7, 15, 25, 160, 148],⟨areaIndex (3,7,9),true,(121367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[135, 145, 174, 175, 178, 86, 20],⟨areaIndex (3,7,8),true,(119109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[135, 7, 173, 9, 184, 18, 170],⟨areaIndex (1,2,7),true,(4817/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[135, 21, 33, 168, 17, 165, 164],⟨areaIndex (2,3,7),true,(170131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[40, 4, 10, 169, 172, 17, 24],⟨areaIndex (2,7,9),true,(129319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[98, 151, 15, 27, 21, 172, 137],⟨areaIndex (1,4,8),false,(628671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[99, 152, 16, 28, 168, 133],⟨areaIndex (2,4,8),false,(161351/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[100, 153, 17, 29, 135, 132],⟨areaIndex (2,8,9),false,(285911/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(285911/500000)⟩, ⟨areaIndex (2,4,8),false,(161351/250000)⟩, ⟨areaIndex (1,4,8),false,(628671/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(129319/1000000)⟩, ⟨areaIndex (2,3,7),true,(170131/1000000)⟩, ⟨areaIndex (1,2,7),true,(4817/50000)⟩,
   ⟨areaIndex (3,7,8),true,(119109/1000000)⟩, ⟨areaIndex (3,7,9),true,(121367/1000000)⟩, ⟨areaIndex (4,7,8),true,(7411/62500)⟩,
   ⟨areaIndex (4,5,9),false,(159913/250000)⟩, ⟨areaIndex (2,5,9),true,(90087/250000)⟩, ⟨areaIndex (1,4,8),true,(3133/10000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[135, 26, 17, 20, 187, 102],⟨areaIndex (0,2,7),true,(148911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[2, 9, 162, 21, 191, 13, 37],⟨areaIndex (0,1,7),true,(137913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 10, 163, 22, 27, 36, 21],⟨areaIndex (1,5,7),true,(40609/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 150, 6, 164, 105, 184, 35],⟨areaIndex (0,5,7),true,(32971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[35, 153, 12, 156, 16, 193, 2],⟨areaIndex (0,1,8),true,(140551/1000000)⟩⟩, .regular ⟨.polynomial 31,[19, 154],⟨areaIndex (1,4,5),true,(87759/125000)⟩⟩,
   .regular ⟨.polynomial 32,[191, 185, 13],⟨areaIndex (0,3,9),true,(307367/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 186, 155],⟨areaIndex (0,5,9),true,(70171/200000)⟩⟩,
   .regular ⟨.polynomial 34,[148, 181, 5],⟨areaIndex (4,5,7),false,(146383/250000)⟩⟩, .regular ⟨.polynomial 35,[13, 170, 15],⟨areaIndex (2,3,8),true,(2389/6250)⟩⟩,
   .regular ⟨.polynomial 36,[27, 13, 158],⟨areaIndex (2,5,9),true,(362733/1000000)⟩⟩, .regular ⟨.polynomial 37,[172, 14, 158],⟨areaIndex (2,8,9),true,(315319/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(315319/1000000)⟩, ⟨areaIndex (2,5,9),true,(362733/1000000)⟩, ⟨areaIndex (2,3,8),true,(2389/6250)⟩,
   ⟨areaIndex (4,5,7),false,(146383/250000)⟩, ⟨areaIndex (0,5,9),true,(70171/200000)⟩, ⟨areaIndex (0,3,9),true,(307367/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(87759/125000)⟩, ⟨areaIndex (0,1,8),true,(140551/1000000)⟩, ⟨areaIndex (0,5,7),true,(32971/200000)⟩,
   ⟨areaIndex (1,5,7),true,(40609/200000)⟩, ⟨areaIndex (0,1,7),true,(137913/1000000)⟩, ⟨areaIndex (0,2,7),true,(148911/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 38,[166, 18, 161],⟨areaIndex (3,5,7),true,(305109/1000000)⟩⟩, .regular ⟨.polynomial 39,[165, 21, 162],⟨areaIndex (4,5,7),true,(4759/15625)⟩⟩,
   .regular ⟨.polynomial 40,[204, 181, 116, 38, 158],⟨areaIndex (1,2,5),true,(56763/500000)⟩⟩, .regular ⟨.polynomial 4,[205, 36, 202, 191, 158],⟨areaIndex (1,2,4),true,(62483/500000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 184, 192, 185, 149],⟨areaIndex (1,2,3),true,(52497/500000)⟩⟩, .regular ⟨.polynomial 8,[187, 6, 185, 184, 118],⟨areaIndex (2,4,9),true,(29843/250000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 4, 191, 185, 158],⟨areaIndex (2,4,7),true,(117263/1000000)⟩⟩, .regular ⟨.polynomial 47,[186, 175, 1, 178, 28],⟨areaIndex (2,3,4),true,(59733/500000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 169, 17, 172, 11],⟨areaIndex (1,5,8),true,(143759/1000000)⟩⟩, .regular ⟨.polynomial 14,[188, 170, 38, 173, 12],⟨areaIndex (2,5,8),true,(2677/20000)⟩⟩,
   .regular ⟨.polynomial 17,[171, 6, 183, 16, 0, 195, 24],⟨areaIndex (2,5,7),true,(28429/200000)⟩⟩, .regular ⟨.polynomial 41,[3, 20, 182, 28, 192, 196, 158],⟨areaIndex (1,3,7),true,(11089/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(11089/100000)⟩, ⟨areaIndex (2,5,7),true,(28429/200000)⟩, ⟨areaIndex (2,5,8),true,(2677/20000)⟩,
   ⟨areaIndex (1,5,8),true,(143759/1000000)⟩, ⟨areaIndex (2,3,4),true,(59733/500000)⟩, ⟨areaIndex (2,4,7),true,(117263/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(29843/250000)⟩, ⟨areaIndex (1,2,3),true,(52497/500000)⟩, ⟨areaIndex (1,2,4),true,(62483/500000)⟩,
   ⟨areaIndex (1,2,5),true,(56763/500000)⟩, ⟨areaIndex (4,5,7),true,(4759/15625)⟩, ⟨areaIndex (3,5,7),true,(305109/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[210, 1, 117, 126, 209, 191, 125],⟨areaIndex (0,4,7),true,(30467/250000)⟩⟩, .regular ⟨.polynomial 21,[9, 174, 19, 186, 10, 33, 160],⟨areaIndex (1,7,8),true,(25629/250000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 174, 185, 29, 193, 33, 127],⟨areaIndex (4,7,9),true,(59743/500000)⟩⟩, .regular ⟨.polynomial 43,[25, 2, 200],⟨areaIndex (0,1,4),true,(352781/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[201, 2, 36],⟨areaIndex (1,4,8),true,(78523/250000)⟩⟩, .regular ⟨.polynomial 45,[6, 32, 177],⟨areaIndex (2,5,9),true,(22779/62500)⟩⟩,
   .regular ⟨.polynomial 46,[0],⟨areaIndex (4,5,9),false,(39721/62500)⟩⟩, .regular ⟨.polynomial 48,[11],⟨areaIndex (2,4,5),false,(440267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[178, 8, 217, 30, 214, 3, 189],⟨areaIndex (4,7,8),true,(29667/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[177, 14, 8, 32, 26, 201, 189],⟨areaIndex (3,7,9),true,(60757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[176, 186, 215, 216, 219, 127, 21],⟨areaIndex (3,7,8),true,(23831/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[176, 8, 214, 10, 225, 19, 211],⟨areaIndex (1,2,7),true,(96377/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(96377/1000000)⟩, ⟨areaIndex (3,7,8),true,(23831/200000)⟩, ⟨areaIndex (3,7,9),true,(60757/500000)⟩,
   ⟨areaIndex (4,7,8),true,(29667/250000)⟩, ⟨areaIndex (2,4,5),false,(440267/500000)⟩, ⟨areaIndex (4,5,9),false,(39721/62500)⟩,
   ⟨areaIndex (2,5,9),true,(22779/62500)⟩, ⟨areaIndex (1,4,8),true,(78523/250000)⟩, ⟨areaIndex (0,1,4),true,(352781/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(59743/500000)⟩, ⟨areaIndex (1,7,8),true,(25629/250000)⟩, ⟨areaIndex (0,4,7),true,(30467/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[176, 22, 33, 209, 19, 16, 205],⟨areaIndex (2,3,7),true,(170463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[39, 4, 11, 210, 213, 19, 25],⟨areaIndex (2,7,9),true,(32547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[139, 192, 16, 28, 22, 213, 178],⟨areaIndex (1,4,8),false,(626793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[140, 193, 17, 29, 19, 7],⟨areaIndex (2,4,8),false,(321337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[141, 194, 18, 30, 176, 173],⟨areaIndex (2,8,9),false,(570959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 27, 18, 22, 228, 143],⟨areaIndex (0,2,7),true,(150529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[2, 9, 203, 23, 232, 14, 37],⟨areaIndex (0,1,7),true,(34817/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 10, 204, 24, 28, 37, 22],⟨areaIndex (1,5,7),true,(204209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 191, 6, 205, 146, 225, 36],⟨areaIndex (0,5,7),true,(10331/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[36, 194, 12, 197, 17, 234, 2],⟨areaIndex (0,1,8),true,(141609/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 195],⟨areaIndex (1,4,5),true,(351183/500000)⟩⟩, .regular ⟨.polynomial 32,[232, 226, 13],⟨areaIndex (0,3,9),true,(153757/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(153757/500000)⟩, ⟨areaIndex (1,4,5),true,(351183/500000)⟩, ⟨areaIndex (0,1,8),true,(141609/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(10331/62500)⟩, ⟨areaIndex (1,5,7),true,(204209/1000000)⟩, ⟨areaIndex (0,1,7),true,(34817/250000)⟩,
   ⟨areaIndex (0,2,7),true,(150529/1000000)⟩, ⟨areaIndex (2,8,9),false,(570959/1000000)⟩, ⟨areaIndex (2,4,8),false,(321337/500000)⟩,
   ⟨areaIndex (1,4,8),false,(626793/1000000)⟩, ⟨areaIndex (2,7,9),true,(32547/250000)⟩, ⟨areaIndex (2,3,7),true,(170463/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[3, 227, 196],⟨areaIndex (0,5,9),true,(5489/15625)⟩⟩, .regular ⟨.polynomial 34,[189, 222, 5],⟨areaIndex (4,5,7),false,(36523/62500)⟩⟩,
   .regular ⟨.polynomial 35,[13, 211, 15],⟨areaIndex (2,3,8),true,(191309/500000)⟩⟩, .regular ⟨.polynomial 36,[28, 13, 199],⟨areaIndex (2,5,9),true,(365333/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[213, 14, 199],⟨areaIndex (2,8,9),true,(79047/250000)⟩⟩, .regular ⟨.polynomial 38,[207, 18, 202],⟨areaIndex (3,5,7),true,(61031/200000)⟩⟩,
   .regular ⟨.polynomial 39,[206, 21, 203],⟨areaIndex (4,5,7),true,(76167/250000)⟩⟩, .regular ⟨.polynomial 40,[245, 222, 157, 39, 199],⟨areaIndex (1,2,5),true,(113637/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[246, 38, 243, 232, 199],⟨areaIndex (1,2,4),true,(125131/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 225, 233, 226, 190],⟨areaIndex (1,2,3),true,(6563/62500)⟩⟩,
   .regular ⟨.polynomial 8,[38, 6, 226, 225, 159],⟨areaIndex (2,4,9),true,(30033/250000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 232, 226, 199],⟨areaIndex (2,4,7),true,(117333/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(117333/1000000)⟩, ⟨areaIndex (2,4,9),true,(30033/250000)⟩, ⟨areaIndex (1,2,3),true,(6563/62500)⟩,
   ⟨areaIndex (1,2,4),true,(125131/1000000)⟩, ⟨areaIndex (1,2,5),true,(113637/1000000)⟩, ⟨areaIndex (4,5,7),true,(76167/250000)⟩,
   ⟨areaIndex (3,5,7),true,(61031/200000)⟩, ⟨areaIndex (2,8,9),true,(79047/250000)⟩, ⟨areaIndex (2,5,9),true,(365333/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(191309/500000)⟩, ⟨areaIndex (4,5,7),false,(36523/62500)⟩, ⟨areaIndex (0,5,9),true,(5489/15625)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[227, 216, 1, 219, 29],⟨areaIndex (2,3,4),true,(2407/20000)⟩⟩, .regular ⟨.polynomial 13,[14, 210, 17, 213, 11],⟨areaIndex (1,5,8),true,(72139/500000)⟩⟩,
   .regular ⟨.polynomial 14,[229, 211, 39, 214, 12],⟨areaIndex (2,5,8),true,(16799/125000)⟩⟩, .regular ⟨.polynomial 17,[212, 6, 224, 16, 0, 236, 24],⟨areaIndex (2,5,7),true,(142719/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 20, 223, 28, 233, 237, 32],⟨areaIndex (1,3,7),true,(27847/250000)⟩⟩, .regular ⟨.polynomial 18,[251, 1, 158, 167, 250, 232, 166],⟨areaIndex (0,4,7),true,(60973/500000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 215, 19, 227, 10, 33, 34],⟨areaIndex (1,7,8),true,(102713/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 215, 226, 29, 234, 33, 168],⟨areaIndex (4,7,9),true,(5989/50000)⟩⟩,
   .regular ⟨.polynomial 43,[25, 2, 241],⟨areaIndex (0,1,4),true,(177107/500000)⟩⟩, .regular ⟨.polynomial 25,[242, 2, 36],⟨areaIndex (1,4,8),true,(314381/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 32, 218],⟨areaIndex (2,5,9),true,(365907/1000000)⟩⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (4,5,9),false,(634093/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(634093/1000000)⟩, ⟨areaIndex (2,5,9),true,(365907/1000000)⟩, ⟨areaIndex (1,4,8),true,(314381/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(177107/500000)⟩, ⟨areaIndex (4,7,9),true,(5989/50000)⟩, ⟨areaIndex (1,7,8),true,(102713/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(60973/500000)⟩, ⟨areaIndex (1,3,7),true,(27847/250000)⟩, ⟨areaIndex (2,5,7),true,(142719/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(16799/125000)⟩, ⟨areaIndex (1,5,8),true,(72139/500000)⟩, ⟨areaIndex (2,3,4),true,(2407/20000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 48,[11],⟨areaIndex (2,4,5),false,(17593/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[219, 8, 258, 30, 255, 3, 230],⟨areaIndex (4,7,8),true,(118701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[218, 14, 8, 32, 26, 242, 230],⟨areaIndex (3,7,9),true,(2431/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[217, 227, 256, 257, 260, 168, 21],⟨areaIndex (3,7,8),true,(119161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[217, 8, 255, 10, 266, 19, 252],⟨areaIndex (1,2,7),true,(19279/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[217, 22, 33, 250, 19, 16, 246],⟨areaIndex (2,3,7),true,(21337/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[39, 4, 11, 251, 254, 19, 25],⟨areaIndex (2,7,9),true,(130561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[180, 233, 16, 28, 22, 254, 219],⟨areaIndex (1,4,8),false,(313081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[181, 234, 17, 29, 19, 7],⟨areaIndex (2,4,8),false,(641283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[182, 235, 18, 30, 217, 214],⟨areaIndex (2,8,9),false,(570671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 27, 18, 22, 269, 184],⟨areaIndex (0,2,7),true,(151161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[2, 9, 244, 23, 273, 14, 37],⟨areaIndex (0,1,7),true,(5591/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(5591/40000)⟩, ⟨areaIndex (0,2,7),true,(151161/1000000)⟩, ⟨areaIndex (2,8,9),false,(570671/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(641283/1000000)⟩, ⟨areaIndex (1,4,8),false,(313081/500000)⟩, ⟨areaIndex (2,7,9),true,(130561/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(21337/125000)⟩, ⟨areaIndex (1,2,7),true,(19279/200000)⟩, ⟨areaIndex (3,7,8),true,(119161/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2431/20000)⟩, ⟨areaIndex (4,7,8),true,(118701/1000000)⟩, ⟨areaIndex (2,4,5),false,(17593/20000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 10, 245, 24, 28, 37, 22],⟨areaIndex (1,5,7),true,(204621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 232, 6, 246, 187, 266, 36],⟨areaIndex (0,5,7),true,(33081/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[36, 235, 12, 238, 17, 275, 2],⟨areaIndex (0,1,8),true,(28403/200000)⟩⟩, .regular ⟨.polynomial 31,[20, 236],⟨areaIndex (1,4,5),true,(702563/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[273, 267, 13],⟨areaIndex (0,3,9),true,(6151/20000)⟩⟩, .regular ⟨.polynomial 33,[3, 268, 237],⟨areaIndex (0,5,9),true,(70281/200000)⟩⟩,
   .regular ⟨.polynomial 34,[230, 263, 5],⟨areaIndex (4,5,7),false,(145989/250000)⟩⟩, .regular ⟨.polynomial 35,[13, 252, 15],⟨areaIndex (2,3,8),true,(382857/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 13, 240],⟨areaIndex (2,5,9),true,(9157/25000)⟩⟩, .regular ⟨.polynomial 37,[254, 14, 240],⟨areaIndex (2,8,9),true,(316561/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[246, 20, 243],⟨areaIndex (4,5,7),true,(304701/1000000)⟩⟩, .regular ⟨.polynomial 40,[285, 262, 197, 38, 239],⟨areaIndex (1,2,5),true,(11369/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(11369/100000)⟩, ⟨areaIndex (4,5,7),true,(304701/1000000)⟩, ⟨areaIndex (2,8,9),true,(316561/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(9157/25000)⟩, ⟨areaIndex (2,3,8),true,(382857/1000000)⟩, ⟨areaIndex (4,5,7),false,(145989/250000)⟩,
   ⟨areaIndex (0,5,9),true,(70281/200000)⟩, ⟨areaIndex (0,3,9),true,(6151/20000)⟩, ⟨areaIndex (1,4,5),true,(702563/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(28403/200000)⟩, ⟨areaIndex (0,5,7),true,(33081/200000)⟩, ⟨areaIndex (1,5,7),true,(204621/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 4,[286, 37, 283, 272, 239],⟨areaIndex (1,2,4),true,(125247/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 265, 273, 266, 230],⟨areaIndex (1,2,3),true,(21003/200000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 5, 266, 265, 199],⟨areaIndex (2,4,9),true,(60307/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 272, 266, 239],⟨areaIndex (2,4,7),true,(58689/500000)⟩⟩,
   .regular ⟨.polynomial 47,[267, 256, 1, 259, 28],⟨areaIndex (2,3,4),true,(24139/200000)⟩⟩, .regular ⟨.polynomial 13,[13, 250, 16, 253, 10],⟨areaIndex (1,5,8),true,(36119/250000)⟩⟩,
   .regular ⟨.polynomial 14,[269, 251, 38, 254, 11],⟨areaIndex (2,5,8),true,(67289/500000)⟩⟩, .regular ⟨.polynomial 17,[252, 6, 264, 15, 0, 276, 23],⟨areaIndex (2,5,7),true,(142937/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 19, 263, 27, 273, 277, 31],⟨areaIndex (1,3,7),true,(111639/1000000)⟩⟩, .regular ⟨.polynomial 18,[291, 1, 198, 207, 290, 272, 206],⟨areaIndex (0,4,7),true,(15247/125000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 255, 18, 267, 10, 32, 33],⟨areaIndex (1,7,8),true,(5143/50000)⟩⟩, .regular ⟨.polynomial 42,[6, 255, 266, 28, 274, 32, 208],⟨areaIndex (4,7,9),true,(119881/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(119881/1000000)⟩, ⟨areaIndex (1,7,8),true,(5143/50000)⟩, ⟨areaIndex (0,4,7),true,(15247/125000)⟩,
   ⟨areaIndex (1,3,7),true,(111639/1000000)⟩, ⟨areaIndex (2,5,7),true,(142937/1000000)⟩, ⟨areaIndex (2,5,8),true,(67289/500000)⟩,
   ⟨areaIndex (1,5,8),true,(36119/250000)⟩, ⟨areaIndex (2,3,4),true,(24139/200000)⟩, ⟨areaIndex (2,4,7),true,(58689/500000)⟩,
   ⟨areaIndex (2,4,9),true,(60307/500000)⟩, ⟨areaIndex (1,2,3),true,(21003/200000)⟩, ⟨areaIndex (1,2,4),true,(125247/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[24, 2, 281],⟨areaIndex (0,1,4),true,(354751/1000000)⟩⟩, .regular ⟨.polynomial 25,[282, 2, 35],⟨areaIndex (1,4,8),true,(314561/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 31, 258],⟨areaIndex (2,5,9),true,(183249/500000)⟩⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (4,5,9),false,(316751/500000)⟩⟩,
   .regular ⟨.polynomial 48,[11],⟨areaIndex (2,4,5),false,(175861/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[259, 8, 298, 29, 295, 3, 270],⟨areaIndex (4,7,8),true,(59361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[258, 14, 8, 31, 25, 282, 270],⟨areaIndex (3,7,9),true,(60783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[256, 7, 294, 9, 305, 18, 291],⟨areaIndex (1,2,7),true,(96407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[256, 21, 31, 289, 18, 15, 285],⟨areaIndex (2,3,7),true,(42697/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[37, 3, 10, 290, 293, 18, 23],⟨areaIndex (2,7,9),true,(6537/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[219, 272, 15, 26, 21, 293, 258],⟨areaIndex (1,4,8),false,(625939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[220, 273, 16, 27, 18, 6],⟨areaIndex (2,4,8),false,(10012/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(10012/15625)⟩, ⟨areaIndex (1,4,8),false,(625939/1000000)⟩, ⟨areaIndex (2,7,9),true,(6537/50000)⟩,
   ⟨areaIndex (2,3,7),true,(42697/250000)⟩, ⟨areaIndex (1,2,7),true,(96407/1000000)⟩, ⟨areaIndex (3,7,9),true,(60783/500000)⟩,
   ⟨areaIndex (4,7,8),true,(59361/500000)⟩, ⟨areaIndex (2,4,5),false,(175861/200000)⟩, ⟨areaIndex (4,5,9),false,(316751/500000)⟩,
   ⟨areaIndex (2,5,9),true,(183249/500000)⟩, ⟨areaIndex (1,4,8),true,(314561/1000000)⟩, ⟨areaIndex (0,1,4),true,(354751/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[221, 274, 17, 28, 256, 253],⟨areaIndex (2,8,9),false,(570573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[8, 26, 17, 21, 308, 223],⟨areaIndex (0,2,7),true,(151409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[2, 8, 283, 22, 312, 13, 35],⟨areaIndex (0,1,7),true,(2187/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 9, 284, 23, 27, 35, 21],⟨areaIndex (1,5,7),true,(204797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 271, 6, 285, 226, 305, 34],⟨areaIndex (0,5,7),true,(33087/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[34, 274, 11, 277, 16, 314, 2],⟨areaIndex (0,1,8),true,(71083/500000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 275],⟨areaIndex (1,4,5),true,(70271/100000)⟩⟩, .regular ⟨.polynomial 32,[312, 306, 12],⟨areaIndex (0,3,9),true,(153783/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 307, 276],⟨areaIndex (0,5,9),true,(70287/200000)⟩⟩, .regular ⟨.polynomial 34,[269, 302, 5],⟨areaIndex (4,5,7),false,(29189/50000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 291, 54],⟨areaIndex (2,3,8),true,(382949/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 13, 279],⟨areaIndex (2,5,9),true,(366677/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(366677/1000000)⟩, ⟨areaIndex (2,3,8),true,(382949/1000000)⟩, ⟨areaIndex (4,5,7),false,(29189/50000)⟩,
   ⟨areaIndex (0,5,9),true,(70287/200000)⟩, ⟨areaIndex (0,3,9),true,(153783/500000)⟩, ⟨areaIndex (1,4,5),true,(70271/100000)⟩,
   ⟨areaIndex (0,1,8),true,(71083/500000)⟩, ⟨areaIndex (0,5,7),true,(33087/200000)⟩, ⟨areaIndex (1,5,7),true,(204797/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2187/15625)⟩, ⟨areaIndex (0,2,7),true,(151409/1000000)⟩, ⟨areaIndex (2,8,9),false,(570573/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[293, 14, 279],⟨areaIndex (2,8,9),true,(15837/50000)⟩⟩, .regular ⟨.polynomial 39,[285, 19, 282],⟨areaIndex (4,5,7),true,(152361/500000)⟩⟩,
   .regular ⟨.polynomial 40,[324, 301, 236, 37, 278],⟨areaIndex (1,2,5),true,(56863/500000)⟩⟩, .regular ⟨.polynomial 4,[325, 36, 322, 311, 278],⟨areaIndex (1,2,4),true,(3133/25000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 304, 312, 305, 269],⟨areaIndex (1,2,3),true,(5251/50000)⟩⟩, .regular ⟨.polynomial 8,[36, 5, 305, 304, 238],⟨areaIndex (2,4,9),true,(60403/500000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 4, 311, 305, 278],⟨areaIndex (2,4,7),true,(58703/500000)⟩⟩, .regular ⟨.polynomial 47,[306, 295, 1, 298, 27],⟨areaIndex (2,3,4),true,(30209/250000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 289, 16, 292, 10],⟨areaIndex (1,5,8),true,(144571/1000000)⟩⟩, .regular ⟨.polynomial 14,[308, 290, 37, 293, 11],⟨areaIndex (2,5,8),true,(134653/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[291, 6, 303, 15, 0, 315, 23],⟨areaIndex (2,5,7),true,(17879/125000)⟩⟩, .regular ⟨.polynomial 41,[3, 19, 302, 27, 312, 316, 30],⟨areaIndex (1,3,7),true,(111741/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(111741/1000000)⟩, ⟨areaIndex (2,5,7),true,(17879/125000)⟩, ⟨areaIndex (2,5,8),true,(134653/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(144571/1000000)⟩, ⟨areaIndex (2,3,4),true,(30209/250000)⟩, ⟨areaIndex (2,4,7),true,(58703/500000)⟩,
   ⟨areaIndex (2,4,9),true,(60403/500000)⟩, ⟨areaIndex (1,2,3),true,(5251/50000)⟩, ⟨areaIndex (1,2,4),true,(3133/25000)⟩,
   ⟨areaIndex (1,2,5),true,(56863/500000)⟩, ⟨areaIndex (4,5,7),true,(152361/500000)⟩, ⟨areaIndex (2,8,9),true,(15837/50000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 18,[330, 1, 237, 246, 329, 311, 245],⟨areaIndex (0,4,7),true,(121989/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 294, 18, 306, 10, 31, 32],⟨areaIndex (1,7,8),true,(102931/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 294, 305, 28, 313, 31, 247],⟨areaIndex (4,7,9),true,(119927/1000000)⟩⟩, .regular ⟨.polynomial 43,[24, 2, 320],⟨areaIndex (0,1,4),true,(354957/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[321, 2, 34],⟨areaIndex (1,4,8),true,(314653/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 31, 297],⟨areaIndex (2,5,9),true,(91693/250000)⟩⟩,
   .regular ⟨.polynomial 46,[0],⟨areaIndex (4,5,9),false,(158307/250000)⟩⟩, .regular ⟨.polynomial 48,[11],⟨areaIndex (2,4,5),false,(219791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[298, 8, 337, 29, 334, 3, 309],⟨areaIndex (4,7,8),true,(118733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[297, 14, 8, 31, 25, 321, 309],⟨areaIndex (3,7,9),true,(4863/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[295, 7, 333, 9, 344, 18, 330],⟨areaIndex (1,2,7),true,(19283/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[295, 21, 31, 328, 18, 15, 324],⟨areaIndex (2,3,7),true,(170827/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(170827/1000000)⟩, ⟨areaIndex (1,2,7),true,(19283/200000)⟩, ⟨areaIndex (3,7,9),true,(4863/40000)⟩,
   ⟨areaIndex (4,7,8),true,(118733/1000000)⟩, ⟨areaIndex (2,4,5),false,(219791/250000)⟩, ⟨areaIndex (4,5,9),false,(158307/250000)⟩,
   ⟨areaIndex (2,5,9),true,(91693/250000)⟩, ⟨areaIndex (1,4,8),true,(314653/1000000)⟩, ⟨areaIndex (0,1,4),true,(354957/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(119927/1000000)⟩, ⟨areaIndex (1,7,8),true,(102931/1000000)⟩, ⟨areaIndex (0,4,7),true,(121989/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[37, 3, 10, 329, 332, 18, 23],⟨areaIndex (2,7,9),true,(26163/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[258, 311, 15, 26, 21, 332, 297],⟨areaIndex (1,4,8),false,(625847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[259, 312, 16, 27, 18, 6],⟨areaIndex (2,4,8),false,(640559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[260, 313, 17, 28, 295, 292],⟨areaIndex (2,8,9),false,(570533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[8, 26, 17, 21, 347, 262],⟨areaIndex (0,2,7),true,(75759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[2, 8, 322, 22, 351, 13, 35],⟨areaIndex (0,1,7),true,(140043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 9, 323, 23, 27, 35, 21],⟨areaIndex (1,5,7),true,(204891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 310, 6, 324, 265, 344, 34],⟨areaIndex (0,5,7),true,(33089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[34, 313, 11, 316, 16, 353, 2],⟨areaIndex (0,1,8),true,(5689/40000)⟩⟩, .regular ⟨.polynomial 31,[19, 314],⟨areaIndex (1,4,5),true,(702781/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[351, 345, 12],⟨areaIndex (0,3,9),true,(12303/40000)⟩⟩, .regular ⟨.polynomial 33,[3, 346, 315],⟨areaIndex (0,5,9),true,(70289/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(70289/200000)⟩, ⟨areaIndex (0,3,9),true,(12303/40000)⟩, ⟨areaIndex (1,4,5),true,(702781/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(5689/40000)⟩, ⟨areaIndex (0,5,7),true,(33089/200000)⟩, ⟨areaIndex (1,5,7),true,(204891/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(140043/1000000)⟩, ⟨areaIndex (0,2,7),true,(75759/500000)⟩, ⟨areaIndex (2,8,9),false,(570533/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(640559/1000000)⟩, ⟨areaIndex (1,4,8),false,(625847/1000000)⟩, ⟨areaIndex (2,7,9),true,(26163/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 34,[308, 341, 5],⟨areaIndex (4,5,7),false,(291843/500000)⟩⟩, .regular ⟨.polynomial 35,[13, 330, 93],⟨areaIndex (2,3,8),true,(95747/250000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 13, 318],⟨areaIndex (2,5,9),true,(366847/1000000)⟩⟩, .regular ⟨.polynomial 37,[332, 14, 318],⟨areaIndex (2,8,9),true,(63363/200000)⟩⟩,
   .regular ⟨.polynomial 39,[324, 19, 321],⟨areaIndex (4,5,7),true,(304733/1000000)⟩⟩, .regular ⟨.polynomial 40,[363, 340, 275, 37, 317],⟨areaIndex (1,2,5),true,(91/800)⟩⟩,
   .regular ⟨.polynomial 4,[364, 36, 361, 350, 317],⟨areaIndex (1,2,4),true,(2507/20000)⟩⟩, .regular ⟨.polynomial 7,[1, 343, 351, 344, 308],⟨areaIndex (1,2,3),true,(105023/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 5, 344, 343, 277],⟨areaIndex (2,4,9),true,(24177/200000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 350, 344, 317],⟨areaIndex (2,4,7),true,(58709/500000)⟩⟩,
   .regular ⟨.polynomial 47,[345, 334, 1, 337, 27],⟨areaIndex (2,3,4),true,(1209/10000)⟩⟩, .regular ⟨.polynomial 13,[13, 328, 16, 331, 10],⟨areaIndex (1,5,8),true,(144621/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(144621/1000000)⟩, ⟨areaIndex (2,3,4),true,(1209/10000)⟩, ⟨areaIndex (2,4,7),true,(58709/500000)⟩,
   ⟨areaIndex (2,4,9),true,(24177/200000)⟩, ⟨areaIndex (1,2,3),true,(105023/1000000)⟩, ⟨areaIndex (1,2,4),true,(2507/20000)⟩,
   ⟨areaIndex (1,2,5),true,(91/800)⟩, ⟨areaIndex (4,5,7),true,(304733/1000000)⟩, ⟨areaIndex (2,8,9),true,(63363/200000)⟩,
   ⟨areaIndex (2,5,9),true,(366847/1000000)⟩, ⟨areaIndex (2,3,8),true,(95747/250000)⟩, ⟨areaIndex (4,5,7),false,(291843/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 14,[347, 329, 37, 332, 11],⟨areaIndex (2,5,8),true,(13469/100000)⟩⟩, .regular ⟨.polynomial 17,[330, 6, 342, 15, 0, 354, 23],⟨areaIndex (2,5,7),true,(143073/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 19, 341, 27, 351, 355, 30],⟨areaIndex (1,3,7),true,(111787/1000000)⟩⟩, .regular ⟨.polynomial 18,[369, 1, 276, 285, 368, 350, 284],⟨areaIndex (0,4,7),true,(60997/500000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 333, 18, 345, 10, 31, 32],⟨areaIndex (1,7,8),true,(102963/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 333, 344, 28, 352, 31, 286],⟨areaIndex (4,7,9),true,(29987/250000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 2, 359],⟨areaIndex (0,1,4),true,(355037/1000000)⟩⟩, .regular ⟨.polynomial 25,[360, 2, 34],⟨areaIndex (1,4,8),true,(39337/125000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 31, 336],⟨areaIndex (2,5,9),true,(45861/125000)⟩⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (4,5,9),false,(79139/125000)⟩⟩,
   .regular ⟨.polynomial 48,[11],⟨areaIndex (2,4,5),false,(8791/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[337, 8, 376, 29, 373, 3, 348],⟨areaIndex (4,7,8),true,(59369/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(59369/500000)⟩, ⟨areaIndex (2,4,5),false,(8791/10000)⟩, ⟨areaIndex (4,5,9),false,(79139/125000)⟩,
   ⟨areaIndex (2,5,9),true,(45861/125000)⟩, ⟨areaIndex (1,4,8),true,(39337/125000)⟩, ⟨areaIndex (0,1,4),true,(355037/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(29987/250000)⟩, ⟨areaIndex (1,7,8),true,(102963/1000000)⟩, ⟨areaIndex (0,4,7),true,(60997/500000)⟩,
   ⟨areaIndex (1,3,7),true,(111787/1000000)⟩, ⟨areaIndex (2,5,7),true,(143073/1000000)⟩, ⟨areaIndex (2,5,8),true,(13469/100000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[336, 14, 8, 31, 25, 360, 348],⟨areaIndex (3,7,9),true,(121579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[334, 7, 372, 9, 383, 18, 369],⟨areaIndex (1,2,7),true,(48209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[334, 21, 31, 367, 18, 15, 363],⟨areaIndex (2,3,7),true,(34169/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[37, 3, 10, 368, 371, 18, 23],⟨areaIndex (2,7,9),true,(65423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[297, 350, 15, 26, 21, 371, 336],⟨areaIndex (1,4,8),false,(312901/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[298, 351, 16, 27, 18, 6],⟨areaIndex (2,4,8),false,(640461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[299, 352, 17, 28, 334, 331],⟨areaIndex (2,8,9),false,(570513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[1, 7, 360, 21, 389, 12, 34],⟨areaIndex (0,1,7),true,(70037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 8, 361, 22, 26, 34, 20],⟨areaIndex (1,5,7),true,(204941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 348, 5, 362, 303, 382, 33],⟨areaIndex (0,5,7),true,(165449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[33, 351, 10, 354, 15, 391, 2],⟨areaIndex (0,1,8),true,(142251/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 352],⟨areaIndex (1,4,5),true,(702813/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(702813/1000000)⟩, ⟨areaIndex (0,1,8),true,(142251/1000000)⟩, ⟨areaIndex (0,5,7),true,(165449/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(204941/1000000)⟩, ⟨areaIndex (0,1,7),true,(70037/500000)⟩, ⟨areaIndex (2,8,9),false,(570513/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(640461/1000000)⟩, ⟨areaIndex (1,4,8),false,(312901/500000)⟩, ⟨areaIndex (2,7,9),true,(65423/500000)⟩,
   ⟨areaIndex (2,3,7),true,(34169/200000)⟩, ⟨areaIndex (1,2,7),true,(48209/500000)⟩, ⟨areaIndex (3,7,9),true,(121579/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 33,[2, 383, 352],⟨areaIndex (0,5,9),true,(351449/1000000)⟩⟩, .regular ⟨.polynomial 34,[345, 378, 4],⟨areaIndex (4,5,7),false,(145909/250000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 367, 130],⟨areaIndex (2,3,8),true,(191503/500000)⟩⟩, .regular ⟨.polynomial 36,[25, 11, 355],⟨areaIndex (2,5,9),true,(366919/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[369, 12, 355],⟨areaIndex (2,8,9),true,(158423/500000)⟩⟩, .regular ⟨.polynomial 39,[361, 17, 358],⟨areaIndex (4,5,7),true,(152369/500000)⟩⟩,
   .regular ⟨.polynomial 40,[400, 377, 312, 35, 354],⟨areaIndex (1,2,5),true,(113759/1000000)⟩⟩, .regular ⟨.polynomial 4,[401, 34, 398, 387, 354],⟨areaIndex (1,2,4),true,(62681/500000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 380, 388, 381, 345],⟨areaIndex (1,2,3),true,(1641/15625)⟩⟩, .regular ⟨.polynomial 8,[34, 5, 381, 380, 314],⟨areaIndex (2,4,9),true,(120921/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 4, 387, 381, 354],⟨areaIndex (2,4,7),true,(117423/1000000)⟩⟩, .regular ⟨.polynomial 47,[382, 371, 1, 374, 25],⟨areaIndex (2,3,4),true,(120927/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(120927/1000000)⟩, ⟨areaIndex (2,4,7),true,(117423/1000000)⟩, ⟨areaIndex (2,4,9),true,(120921/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(1641/15625)⟩, ⟨areaIndex (1,2,4),true,(62681/500000)⟩, ⟨areaIndex (1,2,5),true,(113759/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(152369/500000)⟩, ⟨areaIndex (2,8,9),true,(158423/500000)⟩, ⟨areaIndex (2,5,9),true,(366919/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(191503/500000)⟩, ⟨areaIndex (4,5,7),false,(145909/250000)⟩, ⟨areaIndex (0,5,9),true,(351449/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 13,[12, 365, 15, 368, 10],⟨areaIndex (1,5,8),true,(72323/500000)⟩⟩, .regular ⟨.polynomial 14,[384, 366, 35, 369, 11],⟨areaIndex (2,5,8),true,(33677/250000)⟩⟩,
   .regular ⟨.polynomial 17,[367, 6, 379, 14, 0, 391, 21],⟨areaIndex (2,5,7),true,(143093/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 18, 378, 25, 388, 392, 28],⟨areaIndex (1,3,7),true,(111809/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[406, 1, 313, 322, 405, 387, 321],⟨areaIndex (0,4,7),true,(121997/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 370, 17, 382, 10, 29, 30],⟨areaIndex (1,7,8),true,(102977/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 370, 381, 26, 389, 29, 323],⟨areaIndex (4,7,9),true,(119957/1000000)⟩⟩, .regular ⟨.polynomial 43,[23, 2, 396],⟨areaIndex (0,1,4),true,(355071/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[397, 2, 32],⟨areaIndex (1,4,8),true,(62943/200000)⟩⟩, .regular ⟨.polynomial 45,[6, 29, 373],⟨areaIndex (2,5,9),true,(366939/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[0],⟨areaIndex (4,5,9),false,(633061/1000000)⟩⟩, .regular ⟨.polynomial 48,[11],⟨areaIndex (2,4,5),false,(879073/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(879073/1000000)⟩, ⟨areaIndex (4,5,9),false,(633061/1000000)⟩, ⟨areaIndex (2,5,9),true,(366939/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(62943/200000)⟩, ⟨areaIndex (0,1,4),true,(355071/1000000)⟩, ⟨areaIndex (4,7,9),true,(119957/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(102977/1000000)⟩, ⟨areaIndex (0,4,7),true,(121997/1000000)⟩, ⟨areaIndex (1,3,7),true,(111809/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(143093/1000000)⟩, ⟨areaIndex (2,5,8),true,(33677/250000)⟩, ⟨areaIndex (1,5,8),true,(72323/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[374, 8, 413, 28, 410, 3, 385],⟨areaIndex (4,7,8),true,(5937/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[370, 6, 408, 8, 419, 17, 405],⟨areaIndex (1,2,7),true,(96419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[370, 20, 29, 403, 17, 14, 399],⟨areaIndex (2,3,7),true,(170853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[34, 2, 9, 404, 407, 17, 22],⟨areaIndex (2,7,9),true,(6543/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[333, 386, 14, 25, 20, 407, 372],⟨areaIndex (1,4,8),false,(31289/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[334, 387, 15, 26, 17, 5],⟨areaIndex (2,4,8),false,(640417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[335, 388, 16, 27, 370, 367],⟨areaIndex (2,8,9),false,(71313/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[1, 6, 396, 20, 425, 11, 32],⟨areaIndex (0,1,7),true,(140087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 7, 397, 21, 25, 32, 19],⟨areaIndex (1,5,7),true,(204963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 384, 5, 398, 339, 418, 32],⟨areaIndex (0,5,7),true,(165451/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 387],⟨areaIndex (1,4,5),true,(702827/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 418, 387],⟨areaIndex (0,5,9),true,(351451/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(351451/1000000)⟩, ⟨areaIndex (1,4,5),true,(702827/1000000)⟩, ⟨areaIndex (0,5,7),true,(165451/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(204963/1000000)⟩, ⟨areaIndex (0,1,7),true,(140087/1000000)⟩, ⟨areaIndex (2,8,9),false,(71313/125000)⟩,
   ⟨areaIndex (2,4,8),false,(640417/1000000)⟩, ⟨areaIndex (1,4,8),false,(31289/50000)⟩, ⟨areaIndex (2,7,9),true,(6543/50000)⟩,
   ⟨areaIndex (2,3,7),true,(170853/1000000)⟩, ⟨areaIndex (1,2,7),true,(96419/1000000)⟩, ⟨areaIndex (4,7,8),true,(5937/50000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 34,[380, 413, 3],⟨areaIndex (4,5,7),false,(291807/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 402, 165],⟨areaIndex (2,3,8),true,(191507/500000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 10, 390],⟨areaIndex (2,5,9),true,(366953/1000000)⟩⟩, .regular ⟨.polynomial 37,[404, 11, 390],⟨areaIndex (2,8,9),true,(15843/50000)⟩⟩,
   .regular ⟨.polynomial 39,[396, 15, 393],⟨areaIndex (4,5,7),true,(15237/50000)⟩⟩, .regular ⟨.polynomial 40,[435, 412, 347, 33, 389],⟨areaIndex (1,2,5),true,(113763/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[436, 32, 433, 422, 389],⟨areaIndex (1,2,4),true,(125367/1000000)⟩⟩, .regular ⟨.polynomial 8,[31, 4, 415, 414, 348],⟨areaIndex (2,4,9),true,(15117/125000)⟩⟩,
   .regular ⟨.polynomial 47,[415, 404, 0, 407, 21],⟨areaIndex (2,3,4),true,(120939/1000000)⟩⟩, .regular ⟨.polynomial 14,[416, 398, 30, 401, 8],⟨areaIndex (2,5,8),true,(134717/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[399, 3, 411, 11, 0, 423, 17],⟨areaIndex (2,5,7),true,(71551/500000)⟩⟩, .regular ⟨.polynomial 41,[2, 14, 410, 21, 420, 424, 23],⟨areaIndex (1,3,7),true,(55909/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(55909/500000)⟩, ⟨areaIndex (2,5,7),true,(71551/500000)⟩, ⟨areaIndex (2,5,8),true,(134717/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(120939/1000000)⟩, ⟨areaIndex (2,4,9),true,(15117/125000)⟩, ⟨areaIndex (1,2,4),true,(125367/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(113763/1000000)⟩, ⟨areaIndex (4,5,7),true,(15237/50000)⟩, ⟨areaIndex (2,8,9),true,(15843/50000)⟩,
   ⟨areaIndex (2,5,9),true,(366953/1000000)⟩, ⟨areaIndex (2,3,8),true,(191507/500000)⟩, ⟨areaIndex (4,5,7),false,(291807/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 49,[439, 401, 435, 413, 354, 23, 24],⟨areaIndex (0,7,8),true,(141501/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 402, 14, 414, 7, 24, 25],⟨areaIndex (1,7,8),true,(102983/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 433, 401],⟨areaIndex (0,8,9),true,(327501/1000000)⟩⟩, .regular ⟨.polynomial 25,[428, 1, 26],⟨areaIndex (1,4,8),true,(314723/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7],⟨areaIndex (2,4,5),false,(879061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[403, 5, 442, 21, 439, 1, 414],⟨areaIndex (4,7,8),true,(118741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[25, 0, 4, 431, 434, 10, 14],⟨areaIndex (2,7,9),true,(65433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[360, 413, 9, 17, 10, 2],⟨areaIndex (2,4,8),false,(160099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[361, 414, 10, 18, 396, 393],⟨areaIndex (2,8,9),false,(570499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[0, 408, 2, 422, 1, 13],⟨areaIndex (2,4,7),false,(205947/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(205947/500000)⟩, ⟨areaIndex (2,8,9),false,(570499/1000000)⟩, ⟨areaIndex (2,4,8),false,(160099/250000)⟩,
   ⟨areaIndex (2,7,9),true,(65433/500000)⟩, ⟨areaIndex (4,7,8),true,(118741/1000000)⟩, ⟨areaIndex (2,4,5),false,(879061/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(314723/1000000)⟩, ⟨areaIndex (0,8,9),true,(327501/1000000)⟩, ⟨areaIndex (1,7,8),true,(102983/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(141501/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(351451/1000000)⟩, ⟨areaIndex (0,8,9),true,(327501/1000000)⟩, ⟨areaIndex (1,4,5),true,(702827/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(314723/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(205947/500000)⟩, ⟨areaIndex (2,5,7),true,(71551/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (4,5,7),true,(15237/50000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmppStage1
