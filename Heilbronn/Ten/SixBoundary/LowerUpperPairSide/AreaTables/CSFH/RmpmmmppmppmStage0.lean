module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(658871/1000000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((285539/1000000),(168893/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((108171/250000),(881851/1000000)), ((151981/1000000),(162803/250000)), ((21133/200000),(691893/1000000)), ((21759/50000),(448587/500000)), ((718779/1000000),(1)), ((119863/1000000),(593601/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(813290553/1000000000)⟩, ⟨areaIndex (2,5,9),false,(820868667977/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(325686216019/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(350011933/500000000)⟩, ⟨areaIndex (1,4,9),false,(218187089657/250000000000)⟩,
   ⟨areaIndex (1,4,5),false,(168893/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(63010148521/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(109641080543/125000000000)⟩, ⟨areaIndex (0,1,4),false,(693671313453/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(379361784219/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(285539/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(169247591851/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (813290553/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (820868667977/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (325686216019/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959007739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (350011933/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (218187089657/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (168893/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (63010148521/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (109641080543/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (693671313453/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (379361784219/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (285539/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (169247591851/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 7 0 1 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 7 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 2 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,7,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (4,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms34 : SignedPoly := [((1),[(0,4,9),(2,4,9)]), ((20164/15625),[(0,4,9)]), ((20164/15625),[(0,2,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 0)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,5,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,3,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,9) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (4,5,9) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 7 0 1 4 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 7 1 3 4 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 9 0 1 4 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 5 9 0 2 4 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,4,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,2,4) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 4 0 5 7 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 4 3 5 8 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (3,5,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 54, 19],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 55, 51],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[65, 55, 63, 60, 14],⟨areaIndex (0,1,9),true,(20633/200000)⟩⟩, .regular ⟨.polynomial 2,[66, 50, 63, 52, 17],⟨areaIndex (1,2,5),true,(21697/200000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 39, 41, 40, 8],⟨areaIndex (2,5,7),true,(65067/500000)⟩⟩, .regular ⟨.polynomial 4,[59, 48, 58, 49, 18],⟨areaIndex (4,8,9),true,(130449/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[53, 22, 48, 31, 6],⟨areaIndex (1,5,8),true,(50603/500000)⟩⟩, .regular ⟨.polynomial 6,[45, 23, 39, 32, 7],⟨areaIndex (2,5,8),true,(55631/500000)⟩⟩,
   .regular ⟨.polynomial 7,[62, 48, 58, 52, 6],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 8,[6, 42, 62, 57, 14],⟨areaIndex (0,2,9),true,(26733/250000)⟩⟩,
   .regular ⟨.polynomial 9,[63, 25, 61, 4, 9],⟨areaIndex (4,7,9),true,(110459/1000000)⟩⟩, .regular ⟨.polynomial 10,[28, 73, 62, 58, 63, 57, 18],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (4,7,9),true,(110459/1000000)⟩, ⟨areaIndex (0,2,9),true,(26733/250000)⟩,
   ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(55631/500000)⟩, ⟨areaIndex (1,5,8),true,(50603/500000)⟩,
   ⟨areaIndex (4,8,9),true,(130449/1000000)⟩, ⟨areaIndex (2,5,7),true,(65067/500000)⟩, ⟨areaIndex (1,2,5),true,(21697/200000)⟩,
   ⟨areaIndex (0,1,9),true,(20633/200000)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[27, 71, 62, 47, 63, 46, 14],⟨areaIndex (0,7,8),true,(101441/1000000)⟩⟩, .regular ⟨.polynomial 12,[74, 36, 66, 59, 10, 42, 18],⟨areaIndex (0,3,7),true,(28669/250000)⟩⟩,
   .regular ⟨.polynomial 13,[63, 36, 61, 49, 10, 43, 17],⟨areaIndex (1,4,7),true,(150461/1000000)⟩⟩, .regular ⟨.polynomial 14,[64, 36, 53, 59, 11, 43, 23],⟨areaIndex (2,4,8),true,(12697/125000)⟩⟩,
   .regular ⟨.polynomial 15,[55, 33, 51, 40, 53, 36, 17],⟨areaIndex (3,4,7),true,(94827/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 71, 61],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 69, 41],⟨areaIndex (0,3,9),true,(75169/250000)⟩⟩, .regular ⟨.polynomial 18,[7, 70, 36],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 71, 35],⟨areaIndex (0,8,9),true,(287441/1000000)⟩⟩, .regular ⟨.polynomial 20,[65, 14, 42],⟨areaIndex (1,4,5),true,(143603/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 63, 11],⟨areaIndex (1,4,9),true,(1106/3125)⟩⟩, .regular ⟨.polynomial 22,[60, 58, 6],⟨areaIndex (2,3,4),true,(280827/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(280827/1000000)⟩, ⟨areaIndex (1,4,9),true,(1106/3125)⟩, ⟨areaIndex (1,4,5),true,(143603/500000)⟩,
   ⟨areaIndex (0,8,9),true,(287441/1000000)⟩, ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,3,9),true,(75169/250000)⟩,
   ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (3,4,7),true,(94827/1000000)⟩, ⟨areaIndex (2,4,8),true,(12697/125000)⟩,
   ⟨areaIndex (1,4,7),true,(150461/1000000)⟩, ⟨areaIndex (0,3,7),true,(28669/250000)⟩, ⟨areaIndex (0,7,8),true,(101441/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[8, 16, 45],⟨areaIndex (2,4,5),true,(152919/500000)⟩⟩, .regular ⟨.polynomial 24,[60, 56, 14],⟨areaIndex (2,4,9),true,(296459/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 57, 43],⟨areaIndex (2,5,9),true,(158067/500000)⟩⟩, .regular ⟨.polynomial 26,[48, 21, 43],⟨areaIndex (4,5,9),true,(316449/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10],⟨areaIndex (1,3,4),false,(355937/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(703541/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,5,9),false,(683551/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(341933/500000)⟩⟩,
   .regular ⟨.polynomial 30,[62],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 31,[82],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 32,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[73],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(341933/500000)⟩, ⟨areaIndex (2,5,9),false,(683551/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(703541/1000000)⟩, ⟨areaIndex (1,3,4),false,(355937/500000)⟩, ⟨areaIndex (4,5,9),true,(316449/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(158067/500000)⟩, ⟨areaIndex (2,4,9),true,(296459/1000000)⟩, ⟨areaIndex (2,4,5),true,(152919/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[11],⟨areaIndex (2,3,4),false,(347081/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[50, 81, 91, 28, 34, 46],⟨areaIndex (0,8,9),false,(157577/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[51, 82, 92, 29, 19, 83, 65],⟨areaIndex (3,8,9),true,(145779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[52, 83, 93, 30, 92, 16],⟨areaIndex (4,8,9),true,(140493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[50, 63, 91, 26, 103, 89, 88],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[50, 1, 20, 95, 23, 38],⟨areaIndex (0,1,8),true,(104999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[51, 2, 21, 96, 53, 44],⟨areaIndex (2,8,9),false,(11583/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[5, 58, 94, 30, 100, 71, 70],⟨areaIndex (3,4,7),true,(120443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[6, 59, 95, 31, 97, 4],⟨areaIndex (4,7,9),true,(61563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[52, 68, 86, 91, 105, 101, 25],⟨areaIndex (0,5,7),true,(18537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[53, 69, 87, 92, 4, 101, 25],⟨areaIndex (0,7,8),true,(120273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[54, 70, 88, 93, 91, 75, 7],⟨areaIndex (4,7,8),true,(49637/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49637/500000)⟩, ⟨areaIndex (0,7,8),true,(120273/1000000)⟩, ⟨areaIndex (0,5,7),true,(18537/125000)⟩,
   ⟨areaIndex (4,7,9),true,(61563/500000)⟩, ⟨areaIndex (3,4,7),true,(120443/1000000)⟩, ⟨areaIndex (2,8,9),false,(11583/20000)⟩,
   ⟨areaIndex (0,1,8),true,(104999/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,8,9),true,(140493/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(145779/1000000)⟩, ⟨areaIndex (0,8,9),false,(157577/250000)⟩, ⟨areaIndex (2,3,4),false,(347081/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[54, 69, 41, 92, 7, 83, 43],⟨areaIndex (2,7,8),true,(99509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[55, 70, 42, 93, 95, 5, 75],⟨areaIndex (3,7,8),true,(29193/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[13, 6, 85, 87, 113, 112, 32],⟨areaIndex (0,1,7),true,(1037/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 7, 86, 88, 17, 98, 29],⟨areaIndex (1,5,7),true,(323917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[15, 8, 87, 89, 90, 27],⟨areaIndex (2,5,7),true,(2093/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[16, 9, 88, 90, 18, 83],⟨areaIndex (3,5,7),false,(651511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[17, 10, 89, 91, 24, 18],⟨areaIndex (4,5,7),false,(22241/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[12, 70, 86, 6, 31, 83, 82],⟨areaIndex (3,4,7),true,(123161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 74, 6, 81, 103, 4],⟨areaIndex (1,5,8),true,(132749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 75, 9, 78, 39, 117, 6],⟨areaIndex (0,1,8),true,(65881/500000)⟩⟩,
   .support 34 ⟨areaIndex (0,4,9), areaIndex (2,4,9), areaIndex (0,2,4), (20164/15625)⟩ [111, 60] ⟨areaIndex (0,2,4),true,(171853/500000)⟩, .regular ⟨.polynomial 35,[11, 74],⟨areaIndex (0,4,9),true,(174781/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(174781/250000)⟩, ⟨areaIndex (0,2,4),true,(171853/500000)⟩, ⟨areaIndex (0,1,8),true,(65881/500000)⟩,
   ⟨areaIndex (1,5,8),true,(132749/1000000)⟩, ⟨areaIndex (3,4,7),true,(123161/1000000)⟩, ⟨areaIndex (4,5,7),false,(22241/40000)⟩,
   ⟨areaIndex (3,5,7),false,(651511/1000000)⟩, ⟨areaIndex (2,5,7),true,(2093/15625)⟩, ⟨areaIndex (1,5,7),true,(323917/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(1037/8000)⟩, ⟨areaIndex (3,7,8),true,(29193/250000)⟩, ⟨areaIndex (2,7,8),true,(99509/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[11, 78],⟨areaIndex (2,3,5),true,(699359/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 115, 105],⟨areaIndex (0,1,4),true,(158881/500000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 113, 79],⟨areaIndex (0,5,9),true,(41787/125000)⟩⟩, .regular ⟨.polynomial 39,[16, 114, 78],⟨areaIndex (0,8,9),true,(306273/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 110, 101],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 41,[109, 8, 86],⟨areaIndex (1,4,5),true,(318749/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[51, 107, 21],⟨areaIndex (1,4,9),true,(366587/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 108, 84],⟨areaIndex (1,5,9),true,(509917/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[105, 103, 12],⟨areaIndex (2,3,4),true,(309161/1000000)⟩⟩, .regular ⟨.polynomial 45,[104, 100, 24],⟨areaIndex (2,4,9),true,(154563/500000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 101, 87],⟨areaIndex (2,5,9),true,(19997/62500)⟩⟩, .regular ⟨.polynomial 47,[96, 21, 89],⟨areaIndex (3,5,7),true,(75693/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(75693/250000)⟩, ⟨areaIndex (2,5,9),true,(19997/62500)⟩, ⟨areaIndex (2,4,9),true,(154563/500000)⟩,
   ⟨areaIndex (2,3,4),true,(309161/1000000)⟩, ⟨areaIndex (1,5,9),true,(509917/1000000)⟩, ⟨areaIndex (1,4,9),true,(366587/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(318749/1000000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(306273/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(41787/125000)⟩, ⟨areaIndex (0,1,4),true,(158881/500000)⟩, ⟨areaIndex (2,3,5),true,(699359/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[97, 33, 88],⟨areaIndex (3,5,9),true,(331779/1000000)⟩⟩, .regular ⟨.polynomial 49,[94, 25, 91],⟨areaIndex (4,5,7),true,(142637/500000)⟩⟩,
   .regular ⟨.polynomial 50,[95, 34, 90],⟨areaIndex (4,5,9),true,(326493/1000000)⟩⟩, .regular ⟨.polynomial 1,[138, 15, 13, 65, 87],⟨areaIndex (0,1,9),true,(22573/200000)⟩⟩,
   .regular ⟨.polynomial 4,[130, 9, 16, 120, 89],⟨areaIndex (4,8,9),true,(142879/1000000)⟩⟩, .regular ⟨.polynomial 51,[137, 16, 133, 43, 85],⟨areaIndex (0,2,5),true,(144299/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 94, 7, 103, 45],⟨areaIndex (2,5,8),true,(120431/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 9, 19, 127, 84],⟨areaIndex (0,2,9),true,(4579/40000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 95, 131, 3, 42],⟨areaIndex (4,7,9),true,(62117/500000)⟩⟩, .regular ⟨.polynomial 52,[19, 112, 21, 40, 5, 116, 86],⟨areaIndex (0,2,7),true,(137989/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[112, 41, 16, 119, 129, 117, 53],⟨areaIndex (2,5,7),true,(67919/500000)⟩⟩, .regular ⟨.polynomial 12,[21, 106, 23, 129, 7, 27, 88],⟨areaIndex (0,3,7),true,(62143/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(62143/500000)⟩, ⟨areaIndex (2,5,7),true,(67919/500000)⟩, ⟨areaIndex (0,2,7),true,(137989/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(62117/500000)⟩, ⟨areaIndex (0,2,9),true,(4579/40000)⟩, ⟨areaIndex (2,5,8),true,(120431/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(144299/1000000)⟩, ⟨areaIndex (4,8,9),true,(142879/1000000)⟩, ⟨areaIndex (0,1,9),true,(22573/200000)⟩,
   ⟨areaIndex (4,5,9),true,(326493/1000000)⟩, ⟨areaIndex (4,5,7),true,(142637/500000)⟩, ⟨areaIndex (3,5,9),true,(331779/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[19, 10, 131, 119, 50, 28, 49],⟨areaIndex (1,4,7),true,(48673/250000)⟩⟩, .regular ⟨.polynomial 14,[20, 106, 24, 129, 51, 113, 93],⟨areaIndex (2,4,8),true,(120159/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[24, 102, 130, 23, 140, 18, 54],⟨areaIndex (0,1,8),true,(79009/500000)⟩⟩, .regular ⟨.polynomial 55,[28, 103, 1, 24, 141, 16, 55],⟨areaIndex (0,2,8),true,(148989/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 105, 123, 15, 125, 13, 57],⟨areaIndex (3,4,7),true,(131623/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 143, 133],⟨areaIndex (0,1,4),true,(172009/500000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 144, 4],⟨areaIndex (0,2,4),true,(90537/250000)⟩⟩, .regular ⟨.polynomial 17,[7, 142, 114],⟨areaIndex (0,3,9),true,(155143/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 133, 11],⟨areaIndex (1,4,9),true,(205963/500000)⟩⟩, .regular ⟨.polynomial 22,[130, 128, 4],⟨areaIndex (2,3,4),true,(317623/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 15, 115],⟨areaIndex (2,4,5),true,(33359/100000)⟩⟩, .regular ⟨.polynomial 25,[12, 126, 112],⟨areaIndex (2,5,9),true,(160919/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(160919/500000)⟩, ⟨areaIndex (2,4,5),true,(33359/100000)⟩, ⟨areaIndex (2,3,4),true,(317623/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(205963/500000)⟩, ⟨areaIndex (0,3,9),true,(155143/500000)⟩, ⟨areaIndex (0,2,4),true,(90537/250000)⟩,
   ⟨areaIndex (0,1,4),true,(172009/500000)⟩, ⟨areaIndex (3,4,7),true,(131623/1000000)⟩, ⟨areaIndex (0,2,8),true,(148989/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(79009/500000)⟩, ⟨areaIndex (2,4,8),true,(120159/1000000)⟩, ⟨areaIndex (1,4,7),true,(48673/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[117, 19, 112],⟨areaIndex (4,5,9),true,(328879/1000000)⟩⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (1,3,4),false,(327991/500000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(671121/1000000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(339081/500000)⟩⟩,
   .regular ⟨.polynomial 31,[35],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 32,[40],⟨areaIndex (3,4,5),false,(300641/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(682377/1000000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(66641/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[117, 148, 158, 17, 28, 113],⟨areaIndex (0,8,9),false,(629007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[118, 149, 159, 18, 23, 64, 140],⟨areaIndex (2,7,8),true,(101977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[119, 150, 160, 19, 14, 151, 133],⟨areaIndex (3,8,9),true,(36767/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[120, 151, 161, 20, 47, 14],⟨areaIndex (4,8,9),true,(148957/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(148957/1000000)⟩, ⟨areaIndex (3,8,9),true,(36767/250000)⟩, ⟨areaIndex (2,7,8),true,(101977/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(629007/1000000)⟩, ⟨areaIndex (2,3,4),false,(66641/100000)⟩, ⟨areaIndex (2,4,5),false,(682377/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(300641/1000000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (4,5,9),false,(339081/500000)⟩,
   ⟨areaIndex (2,5,9),false,(671121/1000000)⟩, ⟨areaIndex (1,3,4),false,(327991/500000)⟩, ⟨areaIndex (4,5,9),true,(328879/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[118, 131, 159, 24, 171, 43, 156],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 124, 160, 62, 49, 1],⟨areaIndex (4,7,9),true,(12539/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[117, 133, 151, 156, 170, 166, 47],⟨areaIndex (0,5,7),true,(149451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[118, 134, 152, 157, 24, 166, 47],⟨areaIndex (0,7,8),true,(25953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[119, 135, 153, 158, 156, 140, 4],⟨areaIndex (4,7,8),true,(12549/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[119, 134, 56, 157, 159, 24, 41],⟨areaIndex (3,7,8),true,(122173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 25, 149, 151, 13, 161, 48],⟨areaIndex (1,5,7),true,(346031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 26, 150, 152, 54, 20],⟨areaIndex (2,5,7),true,(144151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 27, 151, 153, 81, 146],⟨areaIndex (3,5,7),false,(80109/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 28, 152, 154, 14, 15],⟨areaIndex (4,5,7),false,(533877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 136, 4, 143, 165, 3],⟨areaIndex (1,5,8),true,(69081/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 137, 5, 144, 58, 3],⟨areaIndex (2,5,8),true,(24481/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(24481/200000)⟩, ⟨areaIndex (1,5,8),true,(69081/500000)⟩, ⟨areaIndex (4,5,7),false,(533877/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(80109/125000)⟩, ⟨areaIndex (2,5,7),true,(144151/1000000)⟩, ⟨areaIndex (1,5,7),true,(346031/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122173/1000000)⟩, ⟨areaIndex (4,7,8),true,(12549/125000)⟩, ⟨areaIndex (0,7,8),true,(25953/200000)⟩,
   ⟨areaIndex (0,5,7),true,(149451/1000000)⟩, ⟨areaIndex (4,7,9),true,(12539/100000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 138, 7, 141, 29, 42, 38],⟨areaIndex (0,2,8),true,(178223/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 136],⟨areaIndex (0,4,9),true,(350121/500000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 140],⟨areaIndex (2,3,5),true,(701827/1000000)⟩⟩, .regular ⟨.polynomial 57,[2, 177, 37],⟨areaIndex (0,2,4),true,(195691/500000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 175, 141],⟨areaIndex (0,5,9),true,(335451/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 176, 140],⟨areaIndex (0,8,9),true,(63153/200000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 172, 163],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 41,[171, 8, 148],⟨areaIndex (1,4,5),true,(162081/500000)⟩⟩,
   .regular ⟨.polynomial 42,[43, 169, 18],⟨areaIndex (1,4,9),true,(206541/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 170, 146],⟨areaIndex (1,5,9),true,(532031/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[44, 10, 151],⟨areaIndex (2,4,5),true,(83891/250000)⟩⟩, .regular ⟨.polynomial 45,[166, 162, 21],⟨areaIndex (2,4,9),true,(31139/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(31139/100000)⟩, ⟨areaIndex (2,4,5),true,(83891/250000)⟩, ⟨areaIndex (1,5,9),true,(532031/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(206541/500000)⟩, ⟨areaIndex (1,4,5),true,(162081/500000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩,
   ⟨areaIndex (0,8,9),true,(63153/200000)⟩, ⟨areaIndex (0,5,9),true,(335451/1000000)⟩, ⟨areaIndex (0,2,4),true,(195691/500000)⟩,
   ⟨areaIndex (2,3,5),true,(701827/1000000)⟩, ⟨areaIndex (0,4,9),true,(350121/500000)⟩, ⟨areaIndex (0,2,8),true,(178223/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[157, 18, 150],⟨areaIndex (3,5,7),true,(308173/1000000)⟩⟩, .regular ⟨.polynomial 48,[158, 26, 149],⟨areaIndex (3,5,9),true,(83267/250000)⟩⟩,
   .regular ⟨.polynomial 49,[155, 21, 152],⟨areaIndex (4,5,7),true,(35799/125000)⟩⟩, .regular ⟨.polynomial 50,[156, 27, 151],⟨areaIndex (4,5,9),true,(334957/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[199, 14, 46, 56, 148],⟨areaIndex (0,1,9),true,(119143/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 172, 174, 6, 33],⟨areaIndex (2,5,7),true,(144771/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[192, 9, 16, 182, 151],⟨areaIndex (4,8,9),true,(74631/500000)⟩⟩, .regular ⟨.polynomial 51,[199, 16, 195, 38, 147],⟨areaIndex (0,2,5),true,(150723/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 158, 2, 165, 23],⟨areaIndex (2,5,8),true,(122853/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 9, 19, 189, 146],⟨areaIndex (0,2,9),true,(117127/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 157, 193, 3, 37],⟨areaIndex (4,7,9),true,(157/1250)⟩⟩, .regular ⟨.polynomial 60,[160, 19, 194, 12, 18, 178, 145],⟨areaIndex (0,5,7),true,(37921/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(37921/250000)⟩, ⟨areaIndex (4,7,9),true,(157/1250)⟩, ⟨areaIndex (0,2,9),true,(117127/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(122853/1000000)⟩, ⟨areaIndex (0,2,5),true,(150723/1000000)⟩, ⟨areaIndex (4,8,9),true,(74631/500000)⟩,
   ⟨areaIndex (2,5,7),true,(144771/1000000)⟩, ⟨areaIndex (0,1,9),true,(119143/1000000)⟩, ⟨areaIndex (4,5,9),true,(334957/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(35799/125000)⟩, ⟨areaIndex (3,5,9),true,(83267/250000)⟩, ⟨areaIndex (3,5,7),true,(308173/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[54, 175, 22, 35, 7, 179, 149],⟨areaIndex (0,2,7),true,(143687/1000000)⟩⟩, .regular ⟨.polynomial 53,[175, 36, 17, 182, 192, 180, 47],⟨areaIndex (2,5,7),true,(37137/250000)⟩⟩,
   .regular ⟨.polynomial 12,[56, 169, 24, 192, 9, 57, 151],⟨areaIndex (0,3,7),true,(32311/250000)⟩⟩, .regular ⟨.polynomial 13,[20, 12, 194, 182, 46, 58, 112],⟨areaIndex (1,4,7),true,(8067/40000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 169, 25, 192, 47, 176, 156],⟨areaIndex (2,4,8),true,(61349/500000)⟩⟩, .regular ⟨.polynomial 54,[59, 165, 193, 24, 203, 19, 49],⟨areaIndex (0,1,8),true,(166139/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[56, 167, 185, 16, 187, 14, 51],⟨areaIndex (3,4,7),true,(27317/200000)⟩⟩, .regular ⟨.polynomial 16,[1, 205, 195],⟨areaIndex (0,1,4),true,(352139/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[31, 206, 3],⟨areaIndex (0,2,4),true,(393921/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 204, 176],⟨areaIndex (0,3,9),true,(78811/250000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 205, 171],⟨areaIndex (0,5,9),true,(84421/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 196, 12],⟨areaIndex (1,4,9),true,(16811/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(16811/40000)⟩, ⟨areaIndex (0,5,9),true,(84421/250000)⟩, ⟨areaIndex (0,3,9),true,(78811/250000)⟩,
   ⟨areaIndex (0,2,4),true,(393921/1000000)⟩, ⟨areaIndex (0,1,4),true,(352139/1000000)⟩, ⟨areaIndex (3,4,7),true,(27317/200000)⟩,
   ⟨areaIndex (0,1,8),true,(166139/1000000)⟩, ⟨areaIndex (2,4,8),true,(61349/500000)⟩, ⟨areaIndex (1,4,7),true,(8067/40000)⟩,
   ⟨areaIndex (0,3,7),true,(32311/250000)⟩, ⟨areaIndex (2,5,7),true,(37137/250000)⟩, ⟨areaIndex (0,2,7),true,(143687/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[193, 191, 5],⟨areaIndex (2,3,4),true,(64517/200000)⟩⟩, .regular ⟨.polynomial 23,[8, 16, 178],⟨areaIndex (2,4,5),true,(338551/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 189, 175],⟨areaIndex (2,5,9),true,(83637/250000)⟩⟩, .regular ⟨.polynomial 26,[180, 20, 175],⟨areaIndex (4,5,9),true,(167631/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,3,4),false,(647861/1000000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(332369/500000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(166363/250000)⟩⟩, .regular ⟨.polynomial 31,[36],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 32,[41],⟨areaIndex (3,4,5),false,(298173/1000000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(135483/200000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(661449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[180, 211, 221, 17, 30, 176],⟨areaIndex (0,8,9),false,(125633/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(125633/200000)⟩, ⟨areaIndex (2,3,4),false,(661449/1000000)⟩, ⟨areaIndex (2,4,5),false,(135483/200000)⟩,
   ⟨areaIndex (3,4,5),false,(298173/1000000)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩, ⟨areaIndex (4,5,9),false,(166363/250000)⟩,
   ⟨areaIndex (2,5,9),false,(332369/500000)⟩, ⟨areaIndex (1,3,4),false,(647861/1000000)⟩, ⟨areaIndex (4,5,9),true,(167631/500000)⟩,
   ⟨areaIndex (2,5,9),true,(83637/250000)⟩, ⟨areaIndex (2,4,5),true,(338551/1000000)⟩, ⟨areaIndex (2,3,4),true,(64517/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[181, 212, 222, 18, 23, 59, 203],⟨areaIndex (2,7,8),true,(103089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[182, 213, 223, 19, 15, 214, 196],⟨areaIndex (3,8,9),true,(36933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[183, 214, 224, 20, 48, 14],⟨areaIndex (4,8,9),true,(75113/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[181, 194, 222, 24, 234, 44, 219],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 187, 223, 60, 50, 1],⟨areaIndex (4,7,9),true,(15739/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[180, 196, 214, 219, 23, 228, 47],⟨areaIndex (0,7,8),true,(33023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[181, 197, 215, 220, 218, 202, 3],⟨areaIndex (4,7,8),true,(1257/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[181, 196, 56, 219, 221, 24, 42],⟨areaIndex (3,7,8),true,(123827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 25, 211, 213, 12, 223, 48],⟨areaIndex (1,5,7),true,(348997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 26, 212, 214, 142, 207],⟨areaIndex (3,5,7),false,(159719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 27, 213, 215, 12, 13],⟨areaIndex (4,5,7),false,(528849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 197, 3, 204, 226, 2],⟨areaIndex (1,5,8),true,(69513/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(69513/500000)⟩, ⟨areaIndex (4,5,7),false,(528849/1000000)⟩, ⟨areaIndex (3,5,7),false,(159719/250000)⟩,
   ⟨areaIndex (1,5,7),true,(348997/1000000)⟩, ⟨areaIndex (3,7,8),true,(123827/1000000)⟩, ⟨areaIndex (4,7,8),true,(1257/12500)⟩,
   ⟨areaIndex (0,7,8),true,(33023/250000)⟩, ⟨areaIndex (4,7,9),true,(15739/125000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(75113/500000)⟩, ⟨areaIndex (3,8,9),true,(36933/250000)⟩, ⟨areaIndex (2,7,8),true,(103089/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 198, 4, 205, 57, 34],⟨areaIndex (2,5,8),true,(123787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 199, 6, 202, 28, 41, 36],⟨areaIndex (0,2,8),true,(189029/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 197],⟨areaIndex (0,4,9),true,(70041/100000)⟩⟩, .regular ⟨.polynomial 36,[14, 201],⟨areaIndex (2,3,5),true,(702939/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[2, 238, 35],⟨areaIndex (0,2,4),true,(404727/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 236, 200],⟨areaIndex (0,8,9),true,(79523/250000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 232, 223],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 41,[231, 7, 208],⟨areaIndex (1,4,5),true,(162513/500000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 229, 15],⟨areaIndex (1,4,9),true,(420587/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 230, 206],⟨areaIndex (1,5,9),true,(534997/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[41, 9, 211],⟨areaIndex (2,4,5),true,(67897/200000)⟩⟩, .regular ⟨.polynomial 45,[226, 222, 18],⟨areaIndex (2,4,9),true,(38989/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(38989/125000)⟩, ⟨areaIndex (2,4,5),true,(67897/200000)⟩, ⟨areaIndex (1,5,9),true,(534997/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(420587/1000000)⟩, ⟨areaIndex (1,4,5),true,(162513/500000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(79523/250000)⟩, ⟨areaIndex (0,2,4),true,(404727/1000000)⟩, ⟨areaIndex (2,3,5),true,(702939/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(70041/100000)⟩, ⟨areaIndex (0,2,8),true,(189029/1000000)⟩, ⟨areaIndex (2,5,8),true,(123787/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[217, 16, 210],⟨areaIndex (3,5,7),true,(309827/1000000)⟩⟩, .regular ⟨.polynomial 48,[218, 23, 209],⟨areaIndex (3,5,9),true,(83433/250000)⟩⟩,
   .regular ⟨.polynomial 49,[215, 19, 212],⟨areaIndex (4,5,7),true,(1791/6250)⟩⟩, .regular ⟨.polynomial 50,[216, 24, 211],⟨areaIndex (4,5,9),true,(168113/500000)⟩⟩,
   .regular ⟨.polynomial 1,[259, 13, 44, 54, 208],⟨areaIndex (0,1,9),true,(24257/200000)⟩⟩, .regular ⟨.polynomial 4,[251, 8, 14, 241, 210],⟨areaIndex (4,8,9),true,(150291/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[258, 14, 254, 34, 206],⟨areaIndex (0,2,5),true,(151559/1000000)⟩⟩, .regular ⟨.polynomial 59,[15, 217, 53, 224, 21],⟨areaIndex (2,5,8),true,(123949/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 8, 17, 248, 205],⟨areaIndex (0,2,9),true,(117981/1000000)⟩⟩, .regular ⟨.polynomial 9,[18, 216, 252, 3, 33],⟨areaIndex (4,7,9),true,(62973/500000)⟩⟩,
   .regular ⟨.polynomial 60,[219, 17, 253, 11, 47, 237, 204],⟨areaIndex (0,5,7),true,(38617/250000)⟩⟩, .regular ⟨.polynomial 52,[51, 234, 20, 31, 6, 238, 208],⟨areaIndex (0,2,7),true,(145049/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(145049/1000000)⟩, ⟨areaIndex (0,5,7),true,(38617/250000)⟩, ⟨areaIndex (4,7,9),true,(62973/500000)⟩,
   ⟨areaIndex (0,2,9),true,(117981/1000000)⟩, ⟨areaIndex (2,5,8),true,(123949/1000000)⟩, ⟨areaIndex (0,2,5),true,(151559/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(150291/1000000)⟩, ⟨areaIndex (0,1,9),true,(24257/200000)⟩, ⟨areaIndex (4,5,9),true,(168113/500000)⟩,
   ⟨areaIndex (4,5,7),true,(1791/6250)⟩, ⟨areaIndex (3,5,9),true,(83433/250000)⟩, ⟨areaIndex (3,5,7),true,(309827/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 53,[234, 32, 16, 241, 251, 239, 43],⟨areaIndex (2,5,7),true,(75289/500000)⟩⟩, .regular ⟨.polynomial 12,[53, 228, 22, 251, 8, 54, 210],⟨areaIndex (0,3,7),true,(6557/50000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 11, 253, 241, 42, 55, 171],⟨areaIndex (1,4,7),true,(101933/500000)⟩⟩, .regular ⟨.polynomial 14,[20, 228, 23, 251, 43, 235, 215],⟨areaIndex (2,4,8),true,(30769/250000)⟩⟩,
   .regular ⟨.polynomial 54,[56, 224, 252, 53, 262, 18, 45],⟨areaIndex (0,1,8),true,(85587/500000)⟩⟩, .regular ⟨.polynomial 15,[52, 226, 244, 15, 246, 13, 47],⟨areaIndex (3,4,7),true,(138861/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 264, 254],⟨areaIndex (0,1,4),true,(178587/500000)⟩⟩, .regular ⟨.polynomial 56,[29, 265, 3],⟨areaIndex (0,2,4),true,(81021/200000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 263, 235],⟨areaIndex (0,3,9),true,(15857/50000)⟩⟩, .regular ⟨.polynomial 18,[10, 264, 230],⟨areaIndex (0,5,9),true,(85117/250000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 255, 12],⟨areaIndex (1,4,9),true,(105703/250000)⟩⟩, .regular ⟨.polynomial 22,[252, 250, 5],⟨areaIndex (2,3,4),true,(324861/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(324861/1000000)⟩, ⟨areaIndex (1,4,9),true,(105703/250000)⟩, ⟨areaIndex (0,5,9),true,(85117/250000)⟩,
   ⟨areaIndex (0,3,9),true,(15857/50000)⟩, ⟨areaIndex (0,2,4),true,(81021/200000)⟩, ⟨areaIndex (0,1,4),true,(178587/500000)⟩,
   ⟨areaIndex (3,4,7),true,(138861/1000000)⟩, ⟨areaIndex (0,1,8),true,(85587/500000)⟩, ⟨areaIndex (2,4,8),true,(30769/250000)⟩,
   ⟨areaIndex (1,4,7),true,(101933/500000)⟩, ⟨areaIndex (0,3,7),true,(6557/50000)⟩, ⟨areaIndex (2,5,7),true,(75289/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[8, 16, 237],⟨areaIndex (2,4,5),true,(13601/40000)⟩⟩, .regular ⟨.polynomial 25,[12, 248, 234],⟨areaIndex (2,5,9),true,(168289/500000)⟩⟩,
   .regular ⟨.polynomial 26,[239, 20, 234],⟨areaIndex (4,5,9),true,(336291/1000000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (1,3,4),false,(321413/500000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(663709/1000000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(331711/500000)⟩⟩,
   .regular ⟨.polynomial 31,[35],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 32,[39],⟨areaIndex (3,4,5),false,(297061/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(675139/1000000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(26399/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[239, 270, 280, 17, 29, 235],⟨areaIndex (0,8,9),false,(313939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[240, 271, 281, 18, 23, 55, 262],⟨areaIndex (2,7,8),true,(103313/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(103313/1000000)⟩, ⟨areaIndex (0,8,9),false,(313939/500000)⟩, ⟨areaIndex (2,3,4),false,(26399/40000)⟩,
   ⟨areaIndex (2,4,5),false,(675139/1000000)⟩, ⟨areaIndex (3,4,5),false,(297061/1000000)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(331711/500000)⟩, ⟨areaIndex (2,5,9),false,(663709/1000000)⟩, ⟨areaIndex (1,3,4),false,(321413/500000)⟩,
   ⟨areaIndex (4,5,9),true,(336291/1000000)⟩, ⟨areaIndex (2,5,9),true,(168289/500000)⟩, ⟨areaIndex (2,4,5),true,(13601/40000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[241, 272, 282, 19, 15, 273, 255],⟨areaIndex (3,8,9),true,(147987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[242, 273, 283, 20, 46, 14],⟨areaIndex (4,8,9),true,(150589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[240, 253, 281, 24, 293, 43, 278],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 246, 282, 57, 48, 1],⟨areaIndex (4,7,9),true,(3939/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[239, 255, 273, 278, 23, 287, 46],⟨areaIndex (0,7,8),true,(26613/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[240, 256, 274, 279, 277, 261, 3],⟨areaIndex (4,7,8),true,(1572/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[240, 255, 54, 278, 280, 24, 41],⟨areaIndex (3,7,8),true,(124429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 25, 270, 272, 12, 282, 47],⟨areaIndex (1,5,7),true,(1092/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 26, 271, 273, 201, 266],⟨areaIndex (3,5,7),false,(638277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 27, 272, 274, 12, 13],⟨areaIndex (4,5,7),false,(263363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 256, 3, 263, 285, 2],⟨areaIndex (1,5,8),true,(139221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 257, 4, 264, 55, 34],⟨areaIndex (2,5,8),true,(124361/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(124361/1000000)⟩, ⟨areaIndex (1,5,8),true,(139221/1000000)⟩, ⟨areaIndex (4,5,7),false,(263363/500000)⟩,
   ⟨areaIndex (3,5,7),false,(638277/1000000)⟩, ⟨areaIndex (1,5,7),true,(1092/3125)⟩, ⟨areaIndex (3,7,8),true,(124429/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(1572/15625)⟩, ⟨areaIndex (0,7,8),true,(26613/200000)⟩, ⟨areaIndex (4,7,9),true,(3939/31250)⟩,
   ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (4,8,9),true,(150589/1000000)⟩, ⟨areaIndex (3,8,9),true,(147987/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 258, 6, 261, 28, 41, 36],⟨areaIndex (0,2,8),true,(12013/62500)⟩⟩, .regular ⟨.polynomial 35,[7, 256],⟨areaIndex (0,4,9),true,(350229/500000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 260],⟨areaIndex (2,3,5),true,(703163/1000000)⟩⟩, .regular ⟨.polynomial 57,[2, 297, 35],⟨areaIndex (0,2,4),true,(102071/250000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 295, 259],⟨areaIndex (0,8,9),true,(63813/200000)⟩⟩, .regular ⟨.polynomial 40,[14, 291, 282],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 41,[290, 7, 267],⟨areaIndex (1,4,5),true,(325221/1000000)⟩⟩, .regular ⟨.polynomial 42,[40, 288, 15],⟨areaIndex (1,4,9),true,(211457/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 289, 265],⟨areaIndex (1,5,9),true,(6693/12500)⟩⟩, .regular ⟨.polynomial 58,[41, 9, 270],⟨areaIndex (2,4,5),true,(340437/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[285, 281, 18],⟨areaIndex (2,4,9),true,(19503/62500)⟩⟩, .regular ⟨.polynomial 47,[276, 16, 269],⟨areaIndex (3,5,7),true,(310429/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(310429/1000000)⟩, ⟨areaIndex (2,4,9),true,(19503/62500)⟩, ⟨areaIndex (2,4,5),true,(340437/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(6693/12500)⟩, ⟨areaIndex (1,4,9),true,(211457/500000)⟩, ⟨areaIndex (1,4,5),true,(325221/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(63813/200000)⟩, ⟨areaIndex (0,2,4),true,(102071/250000)⟩,
   ⟨areaIndex (2,3,5),true,(703163/1000000)⟩, ⟨areaIndex (0,4,9),true,(350229/500000)⟩, ⟨areaIndex (0,2,8),true,(12013/62500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[277, 23, 268],⟨areaIndex (3,5,9),true,(333987/1000000)⟩⟩, .regular ⟨.polynomial 49,[274, 19, 271],⟨areaIndex (4,5,7),true,(17913/62500)⟩⟩,
   .regular ⟨.polynomial 50,[275, 24, 270],⟨areaIndex (4,5,9),true,(336589/1000000)⟩⟩, .regular ⟨.polynomial 1,[318, 13, 44, 54, 267],⟨areaIndex (0,1,9),true,(12231/100000)⟩⟩,
   .regular ⟨.polynomial 4,[310, 8, 14, 300, 269],⟨areaIndex (4,8,9),true,(150609/1000000)⟩⟩, .regular ⟨.polynomial 51,[317, 14, 313, 34, 265],⟨areaIndex (0,2,5),true,(151667/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 276, 53, 283, 21],⟨areaIndex (2,5,8),true,(62197/500000)⟩⟩, .regular ⟨.polynomial 8,[3, 8, 17, 307, 264],⟨areaIndex (0,2,9),true,(29593/250000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 275, 311, 3, 33],⟨areaIndex (4,7,9),true,(63029/500000)⟩⟩, .regular ⟨.polynomial 60,[278, 17, 312, 11, 47, 296, 263],⟨areaIndex (0,5,7),true,(155509/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[287, 11, 278, 46, 9, 54, 37],⟨areaIndex (3,8,9),true,(74309/500000)⟩⟩, .regular ⟨.polynomial 52,[52, 294, 21, 32, 7, 298, 268],⟨areaIndex (0,2,7),true,(145731/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(145731/1000000)⟩, ⟨areaIndex (3,8,9),true,(74309/500000)⟩, ⟨areaIndex (0,5,7),true,(155509/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(63029/500000)⟩, ⟨areaIndex (0,2,9),true,(29593/250000)⟩, ⟨areaIndex (2,5,8),true,(62197/500000)⟩,
   ⟨areaIndex (0,2,5),true,(151667/1000000)⟩, ⟨areaIndex (4,8,9),true,(150609/1000000)⟩, ⟨areaIndex (0,1,9),true,(12231/100000)⟩,
   ⟨areaIndex (4,5,9),true,(336589/1000000)⟩, ⟨areaIndex (4,5,7),true,(17913/62500)⟩, ⟨areaIndex (3,5,9),true,(333987/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 53,[294, 33, 17, 301, 311, 299, 44],⟨areaIndex (2,5,7),true,(151791/1000000)⟩⟩, .regular ⟨.polynomial 12,[54, 288, 23, 311, 9, 55, 270],⟨areaIndex (0,3,7),true,(132161/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 12, 313, 301, 43, 56, 231],⟨areaIndex (1,4,7),true,(102351/500000)⟩⟩, .regular ⟨.polynomial 14,[21, 288, 24, 311, 44, 295, 275],⟨areaIndex (2,4,8),true,(123129/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[57, 284, 312, 54, 322, 19, 46],⟨areaIndex (0,1,8),true,(21607/125000)⟩⟩, .regular ⟨.polynomial 15,[53, 286, 304, 16, 306, 14, 48],⟨areaIndex (3,4,7),true,(69741/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 324, 314],⟨areaIndex (0,1,4),true,(44857/125000)⟩⟩, .regular ⟨.polynomial 56,[30, 325, 3],⟨areaIndex (0,2,4),true,(408337/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 323, 289],⟨areaIndex (0,5,9),true,(341509/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 314, 12],⟨areaIndex (1,4,9),true,(5297/12500)⟩⟩,
   .regular ⟨.polynomial 22,[311, 309, 4],⟨areaIndex (2,3,4),true,(162741/500000)⟩⟩, .regular ⟨.polynomial 23,[7, 16, 296],⟨areaIndex (2,4,5),true,(340523/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(340523/1000000)⟩, ⟨areaIndex (2,3,4),true,(162741/500000)⟩, ⟨areaIndex (1,4,9),true,(5297/12500)⟩,
   ⟨areaIndex (0,5,9),true,(341509/1000000)⟩, ⟨areaIndex (0,2,4),true,(408337/1000000)⟩, ⟨areaIndex (0,1,4),true,(44857/125000)⟩,
   ⟨areaIndex (3,4,7),true,(69741/500000)⟩, ⟨areaIndex (0,1,8),true,(21607/125000)⟩, ⟨areaIndex (2,4,8),true,(123129/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(102351/500000)⟩, ⟨areaIndex (0,3,7),true,(132161/1000000)⟩, ⟨areaIndex (2,5,7),true,(151791/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 25,[11, 307, 293],⟨areaIndex (2,5,9),true,(337791/1000000)⟩⟩, .regular ⟨.polynomial 62,[302, 14, 293],⟨areaIndex (3,5,9),true,(167309/500000)⟩⟩,
   .regular ⟨.polynomial 26,[299, 21, 294],⟨areaIndex (4,5,9),true,(336609/1000000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (1,3,4),false,(80143/125000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(663391/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(662209/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[36],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 32,[40],⟨areaIndex (3,4,5),false,(296837/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (2,4,5),false,(337259/500000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,4),false,(659477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[299, 330, 340, 17, 30, 295],⟨areaIndex (0,8,9),false,(627741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[300, 331, 341, 18, 23, 56, 322],⟨areaIndex (2,7,8),true,(103409/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(103409/1000000)⟩, ⟨areaIndex (0,8,9),false,(627741/1000000)⟩, ⟨areaIndex (2,3,4),false,(659477/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(337259/500000)⟩, ⟨areaIndex (3,4,5),false,(296837/1000000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩,
   ⟨areaIndex (4,5,9),false,(662209/1000000)⟩, ⟨areaIndex (2,5,9),false,(663391/1000000)⟩, ⟨areaIndex (1,3,4),false,(80143/125000)⟩,
   ⟨areaIndex (4,5,9),true,(336609/1000000)⟩, ⟨areaIndex (3,5,9),true,(167309/500000)⟩, ⟨areaIndex (2,5,9),true,(337791/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[301, 332, 342, 19, 46, 14],⟨areaIndex (4,8,9),true,(150723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[299, 312, 340, 23, 352, 43, 337],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 305, 341, 57, 48, 1],⟨areaIndex (4,7,9),true,(63051/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[298, 314, 332, 337, 22, 346, 46],⟨areaIndex (0,7,8),true,(16677/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[299, 315, 333, 338, 336, 320, 3],⟨areaIndex (4,7,8),true,(161/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[299, 314, 54, 337, 339, 23, 41],⟨areaIndex (3,7,8),true,(1947/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 24, 329, 331, 11, 341, 47],⟨areaIndex (1,5,7),true,(43691/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 25, 330, 332, 260, 325],⟨areaIndex (3,5,7),false,(319037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 26, 331, 333, 11, 12],⟨areaIndex (4,5,7),false,(526137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 315, 3, 322, 344, 2],⟨areaIndex (1,5,8),true,(69639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 316, 4, 323, 55, 33],⟨areaIndex (2,5,8),true,(12461/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 317, 6, 320, 27, 41, 35],⟨areaIndex (0,2,8),true,(48321/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(48321/250000)⟩, ⟨areaIndex (2,5,8),true,(12461/100000)⟩, ⟨areaIndex (1,5,8),true,(69639/500000)⟩,
   ⟨areaIndex (4,5,7),false,(526137/1000000)⟩, ⟨areaIndex (3,5,7),false,(319037/500000)⟩, ⟨areaIndex (1,5,7),true,(43691/125000)⟩,
   ⟨areaIndex (3,7,8),true,(1947/15625)⟩, ⟨areaIndex (4,7,8),true,(161/1600)⟩, ⟨areaIndex (0,7,8),true,(16677/125000)⟩,
   ⟨areaIndex (4,7,9),true,(63051/500000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (4,8,9),true,(150723/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[7, 315],⟨areaIndex (0,4,9),true,(28019/40000)⟩⟩, .regular ⟨.polynomial 36,[13, 319],⟨areaIndex (2,3,5),true,(703259/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[2, 356, 34],⟨areaIndex (0,2,4),true,(409413/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 354, 318],⟨areaIndex (0,8,9),true,(39927/125000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 350, 341],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 41,[349, 7, 326],⟨areaIndex (1,4,5),true,(162639/500000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 347, 15],⟨areaIndex (1,4,9),true,(105951/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 348, 324],⟨areaIndex (1,5,9),true,(66941/125000)⟩⟩,
   .regular ⟨.polynomial 58,[40, 9, 329],⟨areaIndex (2,4,5),true,(340739/1000000)⟩⟩, .regular ⟨.polynomial 45,[344, 340, 18],⟨areaIndex (2,4,9),true,(156051/500000)⟩⟩,
   .regular ⟨.polynomial 47,[335, 16, 328],⟨areaIndex (3,5,7),true,(19413/62500)⟩⟩, .regular ⟨.polynomial 49,[332, 18, 329],⟨areaIndex (4,5,7),true,(2293/8000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(2293/8000)⟩, ⟨areaIndex (3,5,7),true,(19413/62500)⟩, ⟨areaIndex (2,4,9),true,(156051/500000)⟩,
   ⟨areaIndex (2,4,5),true,(340739/1000000)⟩, ⟨areaIndex (1,5,9),true,(66941/125000)⟩, ⟨areaIndex (1,4,9),true,(105951/250000)⟩,
   ⟨areaIndex (1,4,5),true,(162639/500000)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,8,9),true,(39927/125000)⟩,
   ⟨areaIndex (0,2,4),true,(409413/1000000)⟩, ⟨areaIndex (2,3,5),true,(703259/1000000)⟩, ⟨areaIndex (0,4,9),true,(28019/40000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 50,[333, 23, 328],⟨areaIndex (4,5,9),true,(336723/1000000)⟩⟩, .regular ⟨.polynomial 1,[376, 12, 42, 53, 325],⟨areaIndex (0,1,9),true,(61349/500000)⟩⟩,
   .regular ⟨.polynomial 4,[368, 7, 13, 358, 327],⟨areaIndex (4,8,9),true,(150731/1000000)⟩⟩, .regular ⟨.polynomial 51,[375, 13, 371, 32, 323],⟨areaIndex (0,2,5),true,(75843/500000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 334, 51, 341, 20],⟨areaIndex (2,5,8),true,(7789/62500)⟩⟩, .regular ⟨.polynomial 8,[3, 7, 16, 365, 322],⟨areaIndex (0,2,9),true,(2963/25000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 333, 369, 3, 31],⟨areaIndex (4,7,9),true,(63053/500000)⟩⟩, .regular ⟨.polynomial 60,[336, 16, 370, 10, 46, 354, 321],⟨areaIndex (0,5,7),true,(77931/500000)⟩⟩,
   .regular ⟨.polynomial 61,[345, 10, 336, 45, 42, 52, 35],⟨areaIndex (3,8,9),true,(14899/100000)⟩⟩, .regular ⟨.polynomial 52,[50, 352, 20, 31, 7, 356, 326],⟨areaIndex (0,2,7),true,(145957/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[352, 32, 16, 359, 369, 357, 42],⟨areaIndex (2,5,7),true,(76099/500000)⟩⟩, .regular ⟨.polynomial 12,[52, 346, 22, 369, 9, 53, 328],⟨areaIndex (0,3,7),true,(132491/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(132491/1000000)⟩, ⟨areaIndex (2,5,7),true,(76099/500000)⟩, ⟨areaIndex (0,2,7),true,(145957/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(14899/100000)⟩, ⟨areaIndex (0,5,7),true,(77931/500000)⟩, ⟨areaIndex (4,7,9),true,(63053/500000)⟩,
   ⟨areaIndex (0,2,9),true,(2963/25000)⟩, ⟨areaIndex (2,5,8),true,(7789/62500)⟩, ⟨areaIndex (0,2,5),true,(75843/500000)⟩,
   ⟨areaIndex (4,8,9),true,(150731/1000000)⟩, ⟨areaIndex (0,1,9),true,(61349/500000)⟩, ⟨areaIndex (4,5,9),true,(336723/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 13,[19, 12, 371, 359, 41, 54, 289],⟨areaIndex (1,4,7),true,(102461/500000)⟩⟩, .regular ⟨.polynomial 14,[20, 346, 23, 369, 42, 353, 333],⟨areaIndex (2,4,8),true,(61571/500000)⟩⟩,
   .regular ⟨.polynomial 54,[55, 342, 370, 53, 380, 18, 44],⟨areaIndex (0,1,8),true,(173567/1000000)⟩⟩, .regular ⟨.polynomial 15,[52, 344, 362, 49, 364, 14, 46],⟨areaIndex (3,4,7),true,(139743/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 382, 372],⟨areaIndex (0,1,4),true,(359567/1000000)⟩⟩, .regular ⟨.polynomial 56,[29, 383, 3],⟨areaIndex (0,2,4),true,(204713/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 381, 347],⟨areaIndex (0,5,9),true,(170931/500000)⟩⟩, .regular ⟨.polynomial 21,[6, 372, 12],⟨areaIndex (1,4,9),true,(106007/250000)⟩⟩,
   .regular ⟨.polynomial 22,[369, 367, 4],⟨areaIndex (2,3,4),true,(325743/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 16, 354],⟨areaIndex (2,4,5),true,(170383/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 365, 351],⟨areaIndex (2,5,9),true,(169099/500000)⟩⟩, .regular ⟨.polynomial 62,[360, 14, 351],⟨areaIndex (3,5,9),true,(33499/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(33499/100000)⟩, ⟨areaIndex (2,5,9),true,(169099/500000)⟩, ⟨areaIndex (2,4,5),true,(170383/500000)⟩,
   ⟨areaIndex (2,3,4),true,(325743/1000000)⟩, ⟨areaIndex (1,4,9),true,(106007/250000)⟩, ⟨areaIndex (0,5,9),true,(170931/500000)⟩,
   ⟨areaIndex (0,2,4),true,(204713/500000)⟩, ⟨areaIndex (0,1,4),true,(359567/1000000)⟩, ⟨areaIndex (3,4,7),true,(139743/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(173567/1000000)⟩, ⟨areaIndex (2,4,8),true,(61571/500000)⟩, ⟨areaIndex (1,4,7),true,(102461/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 26,[357, 21, 352],⟨areaIndex (4,5,9),true,(336731/1000000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (1,3,4),false,(640433/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(663269/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(330901/500000)⟩⟩,
   .regular ⟨.polynomial 31,[35],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 32,[39],⟨areaIndex (3,4,5),false,(296741/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (2,4,5),false,(674257/1000000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,4),false,(329617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[357, 388, 398, 17, 30, 353],⟨areaIndex (0,8,9),false,(627689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[358, 389, 399, 18, 23, 55, 380],⟨areaIndex (2,7,8),true,(1293/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[359, 390, 400, 19, 45, 14],⟨areaIndex (4,8,9),true,(150761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[357, 370, 398, 23, 410, 42, 395],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (4,8,9),true,(150761/1000000)⟩, ⟨areaIndex (2,7,8),true,(1293/12500)⟩,
   ⟨areaIndex (0,8,9),false,(627689/1000000)⟩, ⟨areaIndex (2,3,4),false,(329617/500000)⟩, ⟨areaIndex (2,4,5),false,(674257/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(296741/1000000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (4,5,9),false,(330901/500000)⟩,
   ⟨areaIndex (2,5,9),false,(663269/1000000)⟩, ⟨areaIndex (1,3,4),false,(640433/1000000)⟩, ⟨areaIndex (4,5,9),true,(336731/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 363, 399, 56, 47, 1],⟨areaIndex (4,7,9),true,(126121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[356, 372, 390, 395, 22, 404, 45],⟨areaIndex (0,7,8),true,(33389/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[357, 373, 391, 396, 394, 378, 3],⟨areaIndex (4,7,8),true,(100631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[357, 372, 53, 395, 397, 23, 40],⟨areaIndex (3,7,8),true,(62337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 24, 387, 389, 11, 399, 46],⟨areaIndex (1,5,7),true,(87389/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 25, 388, 390, 318, 383],⟨areaIndex (3,5,7),false,(25519/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 26, 389, 391, 11, 12],⟨areaIndex (4,5,7),false,(525881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 373, 3, 380, 402, 2],⟨areaIndex (1,5,8),true,(139303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 374, 4, 381, 54, 33],⟨areaIndex (2,5,8),true,(124703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 375, 6, 378, 27, 41, 35],⟨areaIndex (0,2,8),true,(96823/500000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 373],⟨areaIndex (0,4,9),true,(700481/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 377],⟨areaIndex (2,3,5),true,(70329/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(70329/100000)⟩, ⟨areaIndex (0,4,9),true,(700481/1000000)⟩, ⟨areaIndex (0,2,8),true,(96823/500000)⟩,
   ⟨areaIndex (2,5,8),true,(124703/1000000)⟩, ⟨areaIndex (1,5,8),true,(139303/1000000)⟩, ⟨areaIndex (4,5,7),false,(525881/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(25519/40000)⟩, ⟨areaIndex (1,5,7),true,(87389/250000)⟩, ⟨areaIndex (3,7,8),true,(62337/500000)⟩,
   ⟨areaIndex (4,7,8),true,(100631/1000000)⟩, ⟨areaIndex (0,7,8),true,(33389/250000)⟩, ⟨areaIndex (4,7,9),true,(126121/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 57,[2, 414, 34],⟨areaIndex (0,2,4),true,(102447/250000)⟩⟩, .regular ⟨.polynomial 39,[11, 412, 376],⟨areaIndex (0,8,9),true,(79889/250000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 408, 399],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩, .regular ⟨.polynomial 41,[407, 7, 384],⟨areaIndex (1,4,5),true,(325303/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 405, 15],⟨areaIndex (1,4,9),true,(424043/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 406, 382],⟨areaIndex (1,5,9),true,(133889/250000)⟩⟩,
   .regular ⟨.polynomial 58,[40, 9, 387],⟨areaIndex (2,4,5),true,(68169/200000)⟩⟩, .regular ⟨.polynomial 45,[402, 398, 18],⟨areaIndex (2,4,9),true,(312121/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[393, 16, 386],⟨areaIndex (3,5,7),true,(155337/500000)⟩⟩, .regular ⟨.polynomial 49,[390, 18, 387],⟨areaIndex (4,5,7),true,(286631/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[391, 23, 386],⟨areaIndex (4,5,9),true,(336761/1000000)⟩⟩, .regular ⟨.polynomial 1,[434, 12, 42, 53, 383],⟨areaIndex (0,1,9),true,(15357/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(15357/125000)⟩, ⟨areaIndex (4,5,9),true,(336761/1000000)⟩, ⟨areaIndex (4,5,7),true,(286631/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(155337/500000)⟩, ⟨areaIndex (2,4,9),true,(312121/1000000)⟩, ⟨areaIndex (2,4,5),true,(68169/200000)⟩,
   ⟨areaIndex (1,5,9),true,(133889/250000)⟩, ⟨areaIndex (1,4,9),true,(424043/1000000)⟩, ⟨areaIndex (1,4,5),true,(325303/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,8,9),true,(79889/250000)⟩, ⟨areaIndex (0,2,4),true,(102447/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 4,[426, 7, 13, 416, 385],⟨areaIndex (4,8,9),true,(37691/250000)⟩⟩, .regular ⟨.polynomial 51,[433, 13, 429, 32, 381],⟨areaIndex (0,2,5),true,(15169/100000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 392, 51, 399, 20],⟨areaIndex (2,5,8),true,(124707/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 7, 16, 423, 380],⟨areaIndex (0,2,9),true,(5929/50000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 391, 427, 3, 31],⟨areaIndex (4,7,9),true,(63061/500000)⟩⟩, .regular ⟨.polynomial 60,[394, 16, 428, 10, 46, 412, 379],⟨areaIndex (0,5,7),true,(155981/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[403, 10, 394, 45, 42, 52, 35],⟨areaIndex (3,8,9),true,(3729/25000)⟩⟩, .regular ⟨.polynomial 52,[50, 410, 20, 31, 7, 414, 384],⟨areaIndex (0,2,7),true,(146051/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[410, 32, 16, 417, 427, 415, 42],⟨areaIndex (2,5,7),true,(15237/100000)⟩⟩, .regular ⟨.polynomial 13,[18, 11, 428, 416, 40, 53, 346],⟨areaIndex (1,4,7),true,(205013/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 403, 22, 426, 41, 410, 390],⟨areaIndex (2,4,8),true,(24629/200000)⟩⟩, .regular ⟨.polynomial 54,[54, 399, 427, 52, 437, 17, 43],⟨areaIndex (0,1,8),true,(173827/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(173827/1000000)⟩, ⟨areaIndex (2,4,8),true,(24629/200000)⟩, ⟨areaIndex (1,4,7),true,(205013/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(15237/100000)⟩, ⟨areaIndex (0,2,7),true,(146051/1000000)⟩, ⟨areaIndex (3,8,9),true,(3729/25000)⟩,
   ⟨areaIndex (0,5,7),true,(155981/1000000)⟩, ⟨areaIndex (4,7,9),true,(63061/500000)⟩, ⟨areaIndex (0,2,9),true,(5929/50000)⟩,
   ⟨areaIndex (2,5,8),true,(124707/1000000)⟩, ⟨areaIndex (0,2,5),true,(15169/100000)⟩, ⟨areaIndex (4,8,9),true,(37691/250000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 15,[51, 401, 419, 48, 421, 13, 45],⟨areaIndex (3,4,7),true,(139863/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 439, 429],⟨areaIndex (0,1,4),true,(359827/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[28, 440, 3],⟨areaIndex (0,2,4),true,(409791/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 438, 404],⟨areaIndex (0,5,9),true,(341981/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 429, 11],⟨areaIndex (1,4,9),true,(84827/200000)⟩⟩, .regular ⟨.polynomial 22,[426, 424, 4],⟨areaIndex (2,3,4),true,(325863/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 15, 411],⟨areaIndex (2,4,5),true,(85213/250000)⟩⟩, .regular ⟨.polynomial 25,[10, 422, 408],⟨areaIndex (2,5,9),true,(33837/100000)⟩⟩,
   .regular ⟨.polynomial 62,[417, 13, 408],⟨areaIndex (3,5,9),true,(8379/25000)⟩⟩, .regular ⟨.polynomial 26,[414, 20, 409],⟨areaIndex (4,5,9),true,(84191/250000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,3,4),false,(640173/1000000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(165809/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(165809/250000)⟩, ⟨areaIndex (1,3,4),false,(640173/1000000)⟩, ⟨areaIndex (4,5,9),true,(84191/250000)⟩,
   ⟨areaIndex (3,5,9),true,(8379/25000)⟩, ⟨areaIndex (2,5,9),true,(33837/100000)⟩, ⟨areaIndex (2,4,5),true,(85213/250000)⟩,
   ⟨areaIndex (2,3,4),true,(325863/1000000)⟩, ⟨areaIndex (1,4,9),true,(84827/200000)⟩, ⟨areaIndex (0,5,9),true,(341981/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(409791/1000000)⟩, ⟨areaIndex (0,1,4),true,(359827/1000000)⟩, ⟨areaIndex (3,4,7),true,(139863/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(66163/100000)⟩⟩, .regular ⟨.polynomial 31,[34],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 32,[38],⟨areaIndex (3,4,5),false,(29671/100000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,4,5),false,(674137/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,4),false,(164787/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[414, 445, 455, 17, 29, 410],⟨areaIndex (0,8,9),false,(156917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[415, 446, 456, 18, 22, 54, 437],⟨areaIndex (2,7,8),true,(103453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[416, 447, 457, 19, 44, 14],⟨areaIndex (4,8,9),true,(18847/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 419, 455, 54, 45, 0],⟨areaIndex (4,7,9),true,(7883/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[412, 428, 446, 451, 21, 460, 43],⟨areaIndex (0,7,8),true,(133609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[413, 429, 447, 452, 450, 434, 2],⟨areaIndex (4,7,8),true,(12579/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[413, 428, 51, 451, 453, 22, 38],⟨areaIndex (3,7,8),true,(62351/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(62351/500000)⟩, ⟨areaIndex (4,7,8),true,(12579/125000)⟩, ⟨areaIndex (0,7,8),true,(133609/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(7883/62500)⟩, ⟨areaIndex (4,8,9),true,(18847/125000)⟩, ⟨areaIndex (2,7,8),true,(103453/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(156917/250000)⟩, ⟨areaIndex (2,3,4),false,(164787/250000)⟩, ⟨areaIndex (2,4,5),false,(674137/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(29671/100000)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩, ⟨areaIndex (4,5,9),false,(66163/100000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 23, 443, 445, 10, 455, 44],⟨areaIndex (1,5,7),true,(174783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 24, 444, 446, 374, 439],⟨areaIndex (3,5,7),false,(31897/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 25, 445, 447, 10, 11],⟨areaIndex (4,5,7),false,(525771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 429, 3, 436, 458, 2],⟨areaIndex (1,5,8),true,(8707/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 430, 4, 437, 52, 31],⟨areaIndex (2,5,8),true,(124739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 431, 6, 434, 26, 39, 33],⟨areaIndex (0,2,8),true,(193781/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 429],⟨areaIndex (0,4,9),true,(350241/500000)⟩⟩, .regular ⟨.polynomial 36,[12, 433],⟨areaIndex (2,3,5),true,(703303/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[2, 470, 33],⟨areaIndex (0,2,4),true,(204963/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 468, 432],⟨areaIndex (0,8,9),true,(319609/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[462, 6, 439],⟨areaIndex (1,4,5),true,(5083/15625)⟩⟩, .regular ⟨.polynomial 42,[37, 460, 14],⟨areaIndex (1,4,9),true,(424141/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(424141/1000000)⟩, ⟨areaIndex (1,4,5),true,(5083/15625)⟩, ⟨areaIndex (0,8,9),true,(319609/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(204963/500000)⟩, ⟨areaIndex (2,3,5),true,(703303/1000000)⟩, ⟨areaIndex (0,4,9),true,(350241/500000)⟩,
   ⟨areaIndex (0,2,8),true,(193781/1000000)⟩, ⟨areaIndex (2,5,8),true,(124739/1000000)⟩, ⟨areaIndex (1,5,8),true,(8707/62500)⟩,
   ⟨areaIndex (4,5,7),false,(525771/1000000)⟩, ⟨areaIndex (3,5,7),false,(31897/50000)⟩, ⟨areaIndex (1,5,7),true,(174783/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 43,[11, 461, 437],⟨areaIndex (1,5,9),true,(267783/500000)⟩⟩, .regular ⟨.polynomial 58,[38, 8, 442],⟨areaIndex (2,4,5),true,(85221/250000)⟩⟩,
   .regular ⟨.polynomial 45,[457, 453, 17],⟨areaIndex (2,4,9),true,(4877/15625)⟩⟩, .regular ⟨.polynomial 47,[448, 15, 441],⟨areaIndex (3,5,7),true,(155351/500000)⟩⟩,
   .regular ⟨.polynomial 49,[445, 17, 442],⟨areaIndex (4,5,7),true,(35829/125000)⟩⟩, .regular ⟨.polynomial 50,[446, 21, 441],⟨areaIndex (4,5,9),true,(42097/125000)⟩⟩,
   .regular ⟨.polynomial 1,[489, 11, 40, 50, 438],⟨areaIndex (0,1,9),true,(24583/200000)⟩⟩, .regular ⟨.polynomial 4,[481, 7, 12, 471, 440],⟨areaIndex (4,8,9),true,(150777/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[488, 12, 484, 30, 436],⟨areaIndex (0,2,5),true,(151691/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 447, 48, 454, 19],⟨areaIndex (2,5,8),true,(124741/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 7, 15, 478, 435],⟨areaIndex (0,2,9),true,(59301/500000)⟩⟩, .regular ⟨.polynomial 60,[448, 14, 482, 9, 43, 466, 433],⟨areaIndex (0,5,7),true,(156023/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(156023/1000000)⟩, ⟨areaIndex (0,2,9),true,(59301/500000)⟩, ⟨areaIndex (2,5,8),true,(124741/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(151691/1000000)⟩, ⟨areaIndex (4,8,9),true,(150777/1000000)⟩, ⟨areaIndex (0,1,9),true,(24583/200000)⟩,
   ⟨areaIndex (4,5,9),true,(42097/125000)⟩, ⟨areaIndex (4,5,7),true,(35829/125000)⟩, ⟨areaIndex (3,5,7),true,(155351/500000)⟩,
   ⟨areaIndex (2,4,9),true,(4877/15625)⟩, ⟨areaIndex (2,4,5),true,(85221/250000)⟩, ⟨areaIndex (1,5,9),true,(267783/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 61,[457, 9, 448, 42, 39, 49, 32],⟨areaIndex (3,8,9),true,(149237/1000000)⟩⟩, .regular ⟨.polynomial 52,[47, 464, 18, 85, 6, 468, 438],⟨areaIndex (0,2,7),true,(29217/200000)⟩⟩,
   .regular ⟨.polynomial 53,[464, 86, 15, 471, 481, 469, 39],⟨areaIndex (2,5,7),true,(76217/500000)⟩⟩, .regular ⟨.polynomial 13,[72, 10, 482, 470, 37, 50, 400],⟨areaIndex (1,4,7),true,(102527/500000)⟩⟩,
   .regular ⟨.polynomial 14,[73, 457, 20, 480, 38, 464, 444],⟨areaIndex (2,4,8),true,(61573/500000)⟩⟩, .regular ⟨.polynomial 54,[51, 453, 481, 49, 491, 16, 40],⟨areaIndex (0,1,8),true,(173927/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[48, 455, 473, 45, 475, 12, 42],⟨areaIndex (3,4,7),true,(17489/125000)⟩⟩, .regular ⟨.polynomial 16,[1, 493, 483],⟨areaIndex (0,1,4),true,(359927/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[26, 494, 3],⟨areaIndex (0,2,4),true,(409927/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 492, 458],⟨areaIndex (0,5,9),true,(342023/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 483, 37],⟨areaIndex (1,4,9),true,(212091/500000)⟩⟩, .regular ⟨.polynomial 22,[480, 478, 4],⟨areaIndex (2,3,4),true,(40739/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(40739/125000)⟩, ⟨areaIndex (1,4,9),true,(212091/500000)⟩, ⟨areaIndex (0,5,9),true,(342023/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(409927/1000000)⟩, ⟨areaIndex (0,1,4),true,(359927/1000000)⟩, ⟨areaIndex (3,4,7),true,(17489/125000)⟩,
   ⟨areaIndex (0,1,8),true,(173927/1000000)⟩, ⟨areaIndex (2,4,8),true,(61573/500000)⟩, ⟨areaIndex (1,4,7),true,(102527/500000)⟩,
   ⟨areaIndex (2,5,7),true,(76217/500000)⟩, ⟨areaIndex (0,2,7),true,(29217/200000)⟩, ⟨areaIndex (3,8,9),true,(149237/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 23,[7, 14, 465],⟨areaIndex (2,4,5),true,(340887/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 476, 462],⟨areaIndex (2,5,9),true,(169217/500000)⟩⟩,
   .regular ⟨.polynomial 62,[471, 13, 462],⟨areaIndex (3,5,9),true,(335237/1000000)⟩⟩, .regular ⟨.polynomial 26,[468, 19, 463],⟨areaIndex (4,5,9),true,(336777/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,3,4),false,(640073/1000000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(663223/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(330783/500000)⟩⟩, .regular ⟨.polynomial 32,[35],⟨areaIndex (3,4,5),false,(296697/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(84261/125000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(659113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[467, 498, 508, 16, 27, 463],⟨areaIndex (0,8,9),false,(31383/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[468, 499, 509, 17, 21, 107, 490],⟨areaIndex (2,7,8),true,(51729/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(51729/500000)⟩, ⟨areaIndex (0,8,9),false,(31383/50000)⟩, ⟨areaIndex (2,3,4),false,(659113/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(84261/125000)⟩, ⟨areaIndex (3,4,5),false,(296697/1000000)⟩, ⟨areaIndex (4,5,9),false,(330783/500000)⟩,
   ⟨areaIndex (2,5,9),false,(663223/1000000)⟩, ⟨areaIndex (1,3,4),false,(640073/1000000)⟩, ⟨areaIndex (4,5,9),true,(336777/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(335237/1000000)⟩, ⟨areaIndex (2,5,9),true,(169217/500000)⟩, ⟨areaIndex (2,4,5),true,(340887/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[469, 500, 510, 18, 41, 13],⟨areaIndex (4,8,9),true,(75391/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 472, 508, 51, 42, 0],⟨areaIndex (4,7,9),true,(126131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[465, 481, 499, 504, 20, 513, 40],⟨areaIndex (0,7,8),true,(133629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[466, 482, 500, 505, 503, 487, 2],⟨areaIndex (4,7,8),true,(100633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[466, 481, 48, 504, 506, 21, 36],⟨areaIndex (3,7,8),true,(62357/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 22, 496, 498, 63, 508, 42],⟨areaIndex (1,5,7),true,(34957/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 23, 497, 499, 427, 492],⟨areaIndex (3,5,7),false,(25517/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 24, 498, 500, 10, 11],⟨areaIndex (4,5,7),false,(262863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 482, 3, 489, 511, 2],⟨areaIndex (1,5,8),true,(34829/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 483, 4, 490, 49, 30],⟨areaIndex (2,5,8),true,(124753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 484, 6, 487, 25, 37, 32],⟨areaIndex (0,2,8),true,(193831/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 482],⟨areaIndex (0,4,9),true,(700483/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(700483/1000000)⟩, ⟨areaIndex (0,2,8),true,(193831/1000000)⟩, ⟨areaIndex (2,5,8),true,(124753/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(34829/250000)⟩, ⟨areaIndex (4,5,7),false,(262863/500000)⟩, ⟨areaIndex (3,5,7),false,(25517/40000)⟩,
   ⟨areaIndex (1,5,7),true,(34957/100000)⟩, ⟨areaIndex (3,7,8),true,(62357/500000)⟩, ⟨areaIndex (4,7,8),true,(100633/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(133629/1000000)⟩, ⟨areaIndex (4,7,9),true,(126131/1000000)⟩, ⟨areaIndex (4,8,9),true,(75391/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 36,[12, 486],⟨areaIndex (2,3,5),true,(175827/250000)⟩⟩, .regular ⟨.polynomial 57,[2, 523, 32],⟨areaIndex (0,2,4),true,(409977/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 521, 485],⟨areaIndex (0,8,9),true,(319629/1000000)⟩⟩, .regular ⟨.polynomial 41,[515, 6, 492],⟨areaIndex (1,4,5),true,(81329/250000)⟩⟩,
   .regular ⟨.polynomial 42,[36, 513, 14],⟨areaIndex (1,4,9),true,(84837/200000)⟩⟩, .regular ⟨.polynomial 43,[11, 514, 490],⟨areaIndex (1,5,9),true,(53557/100000)⟩⟩,
   .regular ⟨.polynomial 58,[37, 8, 495],⟨areaIndex (2,4,5),true,(340899/1000000)⟩⟩, .regular ⟨.polynomial 45,[510, 506, 17],⟨areaIndex (2,4,9),true,(312131/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[501, 15, 494],⟨areaIndex (3,5,7),true,(155357/500000)⟩⟩, .regular ⟨.polynomial 49,[498, 17, 495],⟨areaIndex (4,5,7),true,(286633/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[499, 21, 494],⟨areaIndex (4,5,9),true,(168391/500000)⟩⟩, .regular ⟨.polynomial 1,[542, 11, 39, 48, 491],⟨areaIndex (0,1,9),true,(61469/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(61469/500000)⟩, ⟨areaIndex (4,5,9),true,(168391/500000)⟩, ⟨areaIndex (4,5,7),true,(286633/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(155357/500000)⟩, ⟨areaIndex (2,4,9),true,(312131/1000000)⟩, ⟨areaIndex (2,4,5),true,(340899/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(53557/100000)⟩, ⟨areaIndex (1,4,9),true,(84837/200000)⟩, ⟨areaIndex (1,4,5),true,(81329/250000)⟩,
   ⟨areaIndex (0,8,9),true,(319629/1000000)⟩, ⟨areaIndex (0,2,4),true,(409977/1000000)⟩, ⟨areaIndex (2,3,5),true,(175827/250000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 4,[534, 7, 12, 524, 493],⟨areaIndex (4,8,9),true,(150783/1000000)⟩⟩, .regular ⟨.polynomial 51,[541, 12, 537, 83, 489],⟨areaIndex (0,2,5),true,(37923/250000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 500, 47, 507, 19],⟨areaIndex (2,5,8),true,(62377/500000)⟩⟩, .regular ⟨.polynomial 8,[3, 7, 15, 531, 488],⟨areaIndex (0,2,9),true,(118611/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[501, 14, 535, 9, 42, 519, 486],⟨areaIndex (0,5,7),true,(156039/1000000)⟩⟩, .regular ⟨.polynomial 61,[510, 9, 501, 41, 38, 48, 32],⟨areaIndex (3,8,9),true,(149269/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[46, 517, 18, 138, 6, 521, 491],⟨areaIndex (0,2,7),true,(73049/500000)⟩⟩, .regular ⟨.polynomial 53,[517, 139, 15, 524, 534, 522, 38],⟨areaIndex (2,5,7),true,(76229/500000)⟩⟩,
   .regular ⟨.polynomial 13,[125, 10, 535, 523, 90, 49, 453],⟨areaIndex (1,4,7),true,(20507/100000)⟩⟩, .regular ⟨.polynomial 14,[126, 510, 20, 533, 91, 517, 497],⟨areaIndex (2,4,8),true,(123147/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[50, 506, 534, 48, 544, 16, 39],⟨areaIndex (0,1,8),true,(34793/200000)⟩⟩, .regular ⟨.polynomial 15,[47, 508, 526, 44, 528, 12, 41],⟨areaIndex (3,4,7),true,(69967/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(69967/500000)⟩, ⟨areaIndex (0,1,8),true,(34793/200000)⟩, ⟨areaIndex (2,4,8),true,(123147/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(20507/100000)⟩, ⟨areaIndex (2,5,7),true,(76229/500000)⟩, ⟨areaIndex (0,2,7),true,(73049/500000)⟩,
   ⟨areaIndex (3,8,9),true,(149269/1000000)⟩, ⟨areaIndex (0,5,7),true,(156039/1000000)⟩, ⟨areaIndex (0,2,9),true,(118611/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(62377/500000)⟩, ⟨areaIndex (0,2,5),true,(37923/250000)⟩, ⟨areaIndex (4,8,9),true,(150783/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 16,[1, 546, 536],⟨areaIndex (0,1,4),true,(71993/200000)⟩⟩, .regular ⟨.polynomial 56,[26, 547, 3],⟨areaIndex (0,2,4),true,(204989/500000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 545, 511],⟨areaIndex (0,5,9),true,(342039/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 536, 37],⟨areaIndex (1,4,9),true,(424201/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[533, 531, 4],⟨areaIndex (2,3,4),true,(162967/500000)⟩⟩, .regular ⟨.polynomial 23,[7, 14, 518],⟨areaIndex (2,4,5),true,(340901/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 529, 515],⟨areaIndex (2,5,9),true,(169229/500000)⟩⟩, .regular ⟨.polynomial 62,[524, 13, 515],⟨areaIndex (3,5,9),true,(335269/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[521, 19, 516],⟨areaIndex (4,5,9),true,(336783/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(663217/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(330771/500000)⟩⟩, .regular ⟨.polynomial 32,[34],⟨areaIndex (3,4,5),false,(74173/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(74173/250000)⟩, ⟨areaIndex (4,5,9),false,(330771/500000)⟩, ⟨areaIndex (2,5,9),false,(663217/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(336783/1000000)⟩, ⟨areaIndex (3,5,9),true,(335269/1000000)⟩, ⟨areaIndex (2,5,9),true,(169229/500000)⟩,
   ⟨areaIndex (2,4,5),true,(340901/1000000)⟩, ⟨areaIndex (2,3,4),true,(162967/500000)⟩, ⟨areaIndex (1,4,9),true,(424201/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(342039/1000000)⟩, ⟨areaIndex (0,2,4),true,(204989/500000)⟩, ⟨areaIndex (0,1,4),true,(71993/200000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 33,[7],⟨areaIndex (2,4,5),false,(337033/500000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(659099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[519, 550, 560, 15, 19, 158, 541],⟨areaIndex (2,7,8),true,(103459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[520, 551, 561, 16, 39, 11],⟨areaIndex (4,8,9),true,(30157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[515, 531, 549, 554, 17, 563, 37],⟨areaIndex (0,7,8),true,(133637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[516, 532, 550, 555, 553, 537, 1],⟨areaIndex (4,7,8),true,(50317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[516, 531, 45, 554, 556, 18, 33],⟨areaIndex (3,7,8),true,(124719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 19, 546, 548, 113, 558, 39],⟨areaIndex (1,5,7),true,(349571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 20, 547, 549, 477, 542],⟨areaIndex (3,5,7),false,(3987/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 21, 548, 550, 8, 9],⟨areaIndex (4,5,7),false,(525707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 532, 3, 539, 561, 2],⟨areaIndex (1,5,8),true,(69659/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 533, 4, 540, 46, 27],⟨areaIndex (2,5,8),true,(62379/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(62379/500000)⟩, ⟨areaIndex (1,5,8),true,(69659/500000)⟩, ⟨areaIndex (4,5,7),false,(525707/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(3987/6250)⟩, ⟨areaIndex (1,5,7),true,(349571/1000000)⟩, ⟨areaIndex (3,7,8),true,(124719/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(50317/500000)⟩, ⟨areaIndex (0,7,8),true,(133637/1000000)⟩, ⟨areaIndex (4,8,9),true,(30157/200000)⟩,
   ⟨areaIndex (2,7,8),true,(103459/1000000)⟩, ⟨areaIndex (2,3,4),false,(659099/1000000)⟩, ⟨areaIndex (2,4,5),false,(337033/500000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 534, 6, 537, 22, 34, 29],⟨areaIndex (0,2,8),true,(3877/20000)⟩⟩, .regular ⟨.polynomial 35,[7, 532],⟨areaIndex (0,4,9),true,(175121/250000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 536],⟨areaIndex (2,3,5),true,(703309/1000000)⟩⟩, .regular ⟨.polynomial 57,[2, 573, 29],⟨areaIndex (0,2,4),true,(409997/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 571, 535],⟨areaIndex (0,8,9),true,(319637/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 562, 538],⟨areaIndex (1,5,9),true,(535571/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[32, 6, 543],⟨areaIndex (2,4,5),true,(68181/200000)⟩⟩, .regular ⟨.polynomial 47,[548, 12, 541],⟨areaIndex (3,5,7),true,(310719/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[545, 16, 540],⟨areaIndex (4,5,9),true,(67357/200000)⟩⟩, .regular ⟨.polynomial 1,[588, 7, 32, 41, 537],⟨areaIndex (0,1,9),true,(122947/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[543, 6, 577, 3, 31, 561, 528],⟨areaIndex (0,5,7),true,(31209/200000)⟩⟩, .regular ⟨.polynomial 12,[34, 550, 9, 573, 1, 35, 532],⟨areaIndex (0,3,7),true,(66357/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(66357/500000)⟩, ⟨areaIndex (0,5,7),true,(31209/200000)⟩, ⟨areaIndex (0,1,9),true,(122947/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(67357/200000)⟩, ⟨areaIndex (3,5,7),true,(310719/1000000)⟩, ⟨areaIndex (2,4,5),true,(68181/200000)⟩,
   ⟨areaIndex (1,5,9),true,(535571/1000000)⟩, ⟨areaIndex (0,8,9),true,(319637/1000000)⟩, ⟨areaIndex (0,2,4),true,(409997/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(703309/1000000)⟩, ⟨areaIndex (0,4,9),true,(175121/250000)⟩, ⟨areaIndex (0,2,8),true,(3877/20000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 54,[35, 544, 572, 33, 582, 6, 25],⟨areaIndex (0,1,8),true,(173979/1000000)⟩⟩, .regular ⟨.polynomial 15,[32, 546, 564, 29, 566, 4, 27],⟨areaIndex (3,4,7),true,(139943/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 584, 574],⟨areaIndex (0,1,4),true,(359979/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 582, 554],⟨areaIndex (0,3,9),true,(159357/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 583, 549],⟨areaIndex (0,5,9),true,(68409/200000)⟩⟩, .regular ⟨.polynomial 22,[570, 568, 3],⟨areaIndex (2,3,4),true,(325943/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (1,3,4),false,(640021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[541, 556, 20, 579, 172, 1, 16],⟨areaIndex (2,3,8),true,(351537/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(351537/1000000)⟩, ⟨areaIndex (1,3,4),false,(640021/1000000)⟩, ⟨areaIndex (2,3,4),true,(325943/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(68409/200000)⟩, ⟨areaIndex (0,3,9),true,(159357/500000)⟩, ⟨areaIndex (0,1,4),true,(359979/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(139943/1000000)⟩, ⟨areaIndex (0,1,8),true,(173979/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(159357/500000)⟩, ⟨areaIndex (0,4,9),true,(175121/250000)⟩, ⟨areaIndex (0,5,9),true,(68409/200000)⟩,
   ⟨areaIndex (0,8,9),true,(319637/1000000)⟩, ⟨areaIndex (1,3,4),false,(640021/1000000)⟩, ⟨areaIndex (2,3,4),true,(325943/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(351537/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(310719/1000000)⟩]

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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmppmStage0
