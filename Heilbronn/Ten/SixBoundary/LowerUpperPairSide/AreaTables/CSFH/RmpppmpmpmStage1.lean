module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(18743/40000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((89047/250000),(828591/1000000)), ((81411/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((454801/1000000),(907/1000)), ((154093/1000000),(322507/500000)), ((72437/500000),(622689/1000000)), ((450533/1000000),(893527/1000000)), ((71/100),(1)), ((119863/1000000),(585231/1000000))]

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
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,9),false,(159313418143/250000000000)⟩, ⟨areaIndex (2,4,5),false,(52941740877/62500000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(160585371/250000000)⟩, ⟨areaIndex (1,8,9),false,(397194775629/500000000000)⟩,
   ⟨areaIndex (1,4,5),false,(828591/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(158021735851/200000000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(729273596967/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(35713515407/62500000000)⟩, ⟨areaIndex (0,2,3),false,(34203215849/40000000000)⟩,
   ⟨areaIndex (0,1,3),false,(29087322209/40000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(89047/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(3645908921/10000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(135719842459/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (159313418143/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (52941740877/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (160585371/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (397194775629/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (828591/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (158021735851/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (729273596967/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (35713515407/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (34203215849/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (29087322209/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (89047/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (3645908921/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (135719842459/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation61 : Relation := .six 7 8 0 2 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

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
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[62, 45, 59, 49, 15],⟨areaIndex (1,2,5),true,(2013/20000)⟩⟩, .regular ⟨.polynomial 1,[63, 34, 59, 48, 14],⟨areaIndex (1,2,4),true,(52373/500000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 26, 47, 38, 5],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 26, 57, 37, 5],⟨areaIndex (0,4,7),true,(150717/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 21, 45, 29, 4],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 22, 37, 30, 5],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 50, 40, 67, 2, 55, 14],⟨areaIndex (0,2,7),true,(46747/500000)⟩⟩, .regular ⟨.polynomial 7,[42, 51, 30, 56, 41, 52, 15],⟨areaIndex (2,5,7),true,(39113/250000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 50, 25, 54, 32, 51, 14],⟨areaIndex (3,8,9),true,(93943/1000000)⟩⟩, .regular ⟨.polynomial 9,[70, 43, 53, 67, 65, 7, 13],⟨areaIndex (0,1,7),true,(54173/500000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 68, 60, 45, 61, 44, 11],⟨areaIndex (0,5,7),true,(72953/500000)⟩⟩, .regular ⟨.polynomial 11,[56, 45, 37, 9, 55, 46, 15],⟨areaIndex (1,5,7),true,(39509/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(39509/200000)⟩, ⟨areaIndex (0,5,7),true,(72953/500000)⟩, ⟨areaIndex (0,1,7),true,(54173/500000)⟩,
   ⟨areaIndex (3,8,9),true,(93943/1000000)⟩, ⟨areaIndex (2,5,7),true,(39113/250000)⟩, ⟨areaIndex (0,2,7),true,(46747/500000)⟩,
   ⟨areaIndex (2,5,8),true,(111151/1000000)⟩, ⟨areaIndex (1,5,8),true,(111151/1000000)⟩, ⟨areaIndex (0,4,7),true,(150717/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (1,2,4),true,(52373/500000)⟩, ⟨areaIndex (1,2,5),true,(2013/20000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 37, 65, 50, 69, 42, 24],⟨areaIndex (2,4,8),true,(121683/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 39, 47, 58, 61, 43, 16],⟨areaIndex (1,4,7),true,(21217/200000)⟩⟩,
   .regular ⟨.polynomial 14,[75, 36, 59, 67, 73, 42, 26],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 71, 59],⟨areaIndex (0,1,3),true,(147173/500000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 72, 53],⟨areaIndex (0,2,3),true,(139747/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 67, 35],⟨areaIndex (0,5,9),true,(165953/500000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 4, 47],⟨areaIndex (1,3,4),true,(58417/200000)⟩⟩, .regular ⟨.polynomial 19,[4, 14, 41],⟨areaIndex (1,4,5),true,(31679/100000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 51, 38],⟨areaIndex (2,5,9),true,(85613/250000)⟩⟩, .regular ⟨.polynomial 21,[46, 12, 38],⟨areaIndex (3,5,9),true,(279943/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[55],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[44],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (3,5,9),true,(279943/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(85613/250000)⟩, ⟨areaIndex (1,4,5),true,(31679/100000)⟩, ⟨areaIndex (1,3,4),true,(58417/200000)⟩,
   ⟨areaIndex (0,5,9),true,(165953/500000)⟩, ⟨areaIndex (0,2,3),true,(139747/500000)⟩, ⟨areaIndex (0,1,3),true,(147173/500000)⟩,
   ⟨areaIndex (1,4,8),true,(112639/1000000)⟩, ⟨areaIndex (1,4,7),true,(21217/200000)⟩, ⟨areaIndex (2,4,8),true,(121683/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(164387/250000)⟩⟩, .regular ⟨.polynomial 24,[55],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[80],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 26,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[43, 66, 85, 22, 82, 16, 57],⟨areaIndex (4,7,8),true,(96119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[41, 52, 82, 83, 92, 28, 29],⟨areaIndex (1,2,8),true,(95473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[42, 53, 83, 84, 15, 12, 76],⟨areaIndex (1,3,8),true,(343627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[43, 54, 84, 85, 22, 18, 20],⟨areaIndex (1,7,8),true,(29509/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[44, 55, 85, 86, 89, 62, 59],⟨areaIndex (3,7,8),true,(116719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[45, 56, 86, 87, 89, 61, 12],⟨areaIndex (3,8,9),true,(140559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[45, 55, 85, 31, 97, 33, 82],⟨areaIndex (1,2,7),true,(94241/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94241/1000000)⟩, ⟨areaIndex (3,8,9),true,(140559/1000000)⟩, ⟨areaIndex (3,7,8),true,(116719/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(29509/250000)⟩, ⟨areaIndex (1,3,8),true,(343627/1000000)⟩, ⟨areaIndex (1,2,8),true,(95473/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(96119/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(164387/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[43, 62, 24, 80, 83, 72, 15],⟨areaIndex (2,7,9),true,(116429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[43, 59, 32, 22, 1, 71, 29],⟨areaIndex (2,7,8),true,(25441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[43, 54, 78, 5, 19, 66, 65],⟨areaIndex (3,4,7),true,(116307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[43, 0, 73, 76, 101, 23, 99],⟨areaIndex (0,1,7),true,(8021/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[44, 1, 74, 77, 39, 85, 20],⟨areaIndex (1,5,7),true,(4357/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[45, 2, 75, 78, 10, 9, 26],⟨areaIndex (1,7,8),true,(66943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[46, 3, 76, 79, 14, 72],⟨areaIndex (3,5,7),false,(6309/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[47, 4, 77, 80, 20, 14],⟨areaIndex (4,5,7),false,(556527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[21, 66, 38, 31, 45, 20],⟨areaIndex (2,8,9),false,(61509/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[46, 65, 8, 79, 18, 99, 27],⟨areaIndex (0,5,7),true,(286721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 62, 9, 8, 85, 74, 73],⟨areaIndex (3,4,7),true,(60561/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[21, 64, 12, 72, 54, 44],⟨areaIndex (1,3,8),false,(4657/6250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(4657/6250)⟩, ⟨areaIndex (3,4,7),true,(60561/500000)⟩, ⟨areaIndex (0,5,7),true,(286721/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(61509/100000)⟩, ⟨areaIndex (4,5,7),false,(556527/1000000)⟩, ⟨areaIndex (3,5,7),false,(6309/10000)⟩,
   ⟨areaIndex (1,7,8),true,(66943/500000)⟩, ⟨areaIndex (1,5,7),true,(4357/20000)⟩, ⟨areaIndex (0,1,7),true,(8021/62500)⟩,
   ⟨areaIndex (3,4,7),true,(116307/1000000)⟩, ⟨areaIndex (2,7,8),true,(25441/250000)⟩, ⟨areaIndex (2,7,9),true,(116429/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 67, 18, 70, 102, 2],⟨areaIndex (0,5,8),true,(11817/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 68, 19, 71, 47, 48, 13],⟨areaIndex (1,2,8),true,(97103/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 69],⟨areaIndex (1,3,5),true,(91717/125000)⟩⟩, .regular ⟨.polynomial 28,[13, 70],⟨areaIndex (2,3,5),true,(350807/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 108, 96],⟨areaIndex (0,1,3),true,(9823/31250)⟩⟩, .regular ⟨.polynomial 30,[106, 4, 75],⟨areaIndex (0,4,5),true,(35067/125000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 104, 72],⟨areaIndex (0,5,9),true,(472721/1000000)⟩⟩, .regular ⟨.polynomial 32,[89, 18, 75],⟨areaIndex (2,4,9),true,(302429/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[48, 19, 74],⟨areaIndex (2,5,9),true,(365881/1000000)⟩⟩, .regular ⟨.polynomial 34,[19, 20, 73],⟨areaIndex (2,8,9),true,(311193/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[83, 24, 77],⟨areaIndex (3,5,7),true,(302719/1000000)⟩⟩, .regular ⟨.polynomial 36,[84, 24, 76],⟨areaIndex (3,5,9),true,(326559/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(326559/1000000)⟩, ⟨areaIndex (3,5,7),true,(302719/1000000)⟩, ⟨areaIndex (2,8,9),true,(311193/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(365881/1000000)⟩, ⟨areaIndex (2,4,9),true,(302429/1000000)⟩, ⟨areaIndex (0,5,9),true,(472721/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(35067/125000)⟩, ⟨areaIndex (0,1,3),true,(9823/31250)⟩, ⟨areaIndex (2,3,5),true,(350807/500000)⟩,
   ⟨areaIndex (1,3,5),true,(91717/125000)⟩, ⟨areaIndex (1,2,8),true,(97103/1000000)⟩, ⟨areaIndex (0,5,8),true,(11817/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[82, 30, 79],⟨areaIndex (4,5,7),true,(282119/1000000)⟩⟩, .regular ⟨.polynomial 38,[123, 9, 34, 110, 75],⟨areaIndex (1,2,5),true,(106653/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[124, 6, 120, 109, 75],⟨areaIndex (1,2,4),true,(108559/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 99, 110, 11, 39],⟨areaIndex (1,2,3),true,(1629/15625)⟩⟩,
   .regular ⟨.polynomial 40,[0, 5, 108, 12, 71],⟨areaIndex (2,3,7),true,(97771/1000000)⟩⟩, .regular ⟨.polynomial 3,[123, 4, 11, 99, 42],⟨areaIndex (0,4,7),true,(35769/200000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 83, 11, 88, 41],⟨areaIndex (0,5,8),true,(13317/125000)⟩⟩, .regular ⟨.polynomial 42,[16, 86, 26, 92, 24],⟨areaIndex (1,5,8),true,(140271/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 87, 60, 93, 25],⟨areaIndex (2,5,8),true,(63243/500000)⟩⟩, .regular ⟨.polynomial 44,[42, 113, 61, 16, 23, 5, 76],⟨areaIndex (0,2,7),true,(5303/50000)⟩⟩,
   .regular ⟨.polynomial 7,[105, 114, 9, 6, 104, 19, 78],⟨areaIndex (2,5,7),true,(33103/200000)⟩⟩, .regular ⟨.polynomial 45,[11, 35, 14, 115, 107, 30, 43],⟨areaIndex (1,7,9),true,(11723/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(11723/125000)⟩, ⟨areaIndex (2,5,7),true,(33103/200000)⟩, ⟨areaIndex (0,2,7),true,(5303/50000)⟩,
   ⟨areaIndex (2,5,8),true,(63243/500000)⟩, ⟨areaIndex (1,5,8),true,(140271/1000000)⟩, ⟨areaIndex (0,5,8),true,(13317/125000)⟩,
   ⟨areaIndex (0,4,7),true,(35769/200000)⟩, ⟨areaIndex (2,3,7),true,(97771/1000000)⟩, ⟨areaIndex (1,2,3),true,(1629/15625)⟩,
   ⟨areaIndex (1,2,4),true,(108559/1000000)⟩, ⟨areaIndex (1,2,5),true,(106653/1000000)⟩, ⟨areaIndex (4,5,7),true,(282119/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[8, 11, 21, 106, 10, 25, 44],⟨areaIndex (1,4,7),true,(24381/200000)⟩⟩, .regular ⟨.polynomial 14,[20, 95, 22, 126, 132, 101, 85],⟨areaIndex (1,4,8),true,(120571/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[57, 96, 22, 127, 47, 102, 86],⟨areaIndex (2,4,8),true,(133149/1000000)⟩⟩, .regular ⟨.polynomial 48,[15, 128, 20, 103, 130, 97, 87],⟨areaIndex (4,8,9),true,(7121/62500)⟩⟩,
   .regular ⟨.polynomial 16,[6, 132, 11],⟨areaIndex (0,2,3),true,(296831/1000000)⟩⟩, .regular ⟨.polynomial 49,[130, 10, 99],⟨areaIndex (0,4,5),true,(36567/125000)⟩⟩,
   .regular ⟨.polynomial 18,[122, 5, 31],⟨areaIndex (1,3,4),true,(336027/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 11, 101],⟨areaIndex (1,4,5),true,(176921/500000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 114, 33],⟨areaIndex (2,3,4),true,(311893/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 44, 99],⟨areaIndex (2,5,9),true,(11717/31250)⟩⟩,
   .regular ⟨.polynomial 51,[104, 6, 99],⟨areaIndex (4,5,9),true,(9373/31250)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(21877/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(21877/31250)⟩, ⟨areaIndex (4,5,9),true,(9373/31250)⟩, ⟨areaIndex (2,5,9),true,(11717/31250)⟩,
   ⟨areaIndex (2,3,4),true,(311893/1000000)⟩, ⟨areaIndex (1,4,5),true,(176921/500000)⟩, ⟨areaIndex (1,3,4),true,(336027/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(36567/125000)⟩, ⟨areaIndex (0,2,3),true,(296831/1000000)⟩, ⟨areaIndex (4,8,9),true,(7121/62500)⟩,
   ⟨areaIndex (2,4,8),true,(133149/1000000)⟩, ⟨areaIndex (1,4,8),true,(120571/1000000)⟩, ⟨areaIndex (1,4,7),true,(24381/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[2],⟨areaIndex (4,5,9),false,(19533/31250)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (0,2,5),true,(36567/125000)⟩⟩,
   .regular ⟨.polynomial 26,[34],⟨areaIndex (3,4,5),false,(149193/500000)⟩⟩, .regular ⟨.polynomial 52,[6],⟨areaIndex (2,4,5),false,(688107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[102, 23, 144, 18, 141, 13, 116],⟨areaIndex (4,7,8),true,(48683/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[100, 111, 22, 142, 36, 10, 38],⟨areaIndex (1,3,8),true,(92747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[101, 112, 23, 143, 50, 17, 49],⟨areaIndex (1,7,8),true,(1687/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[102, 113, 24, 144, 14, 10, 39],⟨areaIndex (2,3,8),true,(7013/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[103, 114, 25, 145, 22, 126, 21],⟨areaIndex (2,7,8),true,(12989/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[104, 115, 26, 146, 149, 46, 34],⟨areaIndex (3,7,8),true,(30963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[105, 116, 27, 147, 149, 121, 34],⟨areaIndex (3,8,9),true,(146503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[105, 115, 145, 29, 157, 32, 142],⟨areaIndex (1,2,7),true,(23661/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(23661/250000)⟩, ⟨areaIndex (3,8,9),true,(146503/1000000)⟩, ⟨areaIndex (3,7,8),true,(30963/250000)⟩,
   ⟨areaIndex (2,7,8),true,(12989/125000)⟩, ⟨areaIndex (2,3,8),true,(7013/20000)⟩, ⟨areaIndex (1,7,8),true,(1687/12500)⟩,
   ⟨areaIndex (1,3,8),true,(92747/250000)⟩, ⟨areaIndex (4,7,8),true,(48683/500000)⟩, ⟨areaIndex (2,4,5),false,(688107/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(149193/500000)⟩, ⟨areaIndex (0,2,5),true,(36567/125000)⟩, ⟨areaIndex (4,5,9),false,(19533/31250)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[48, 2, 5, 140, 143, 132, 38],⟨areaIndex (2,7,9),true,(120233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[102, 113, 25, 6, 18, 125, 124],⟨areaIndex (3,4,7),true,(121451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[102, 0, 132, 33, 36, 47, 18],⟨areaIndex (1,5,7),true,(58767/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[103, 1, 133, 34, 49, 9, 25],⟨areaIndex (1,7,8),true,(17541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[104, 2, 134, 35, 72, 130],⟨areaIndex (3,5,7),false,(38967/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[105, 3, 135, 36, 13, 14],⟨areaIndex (4,5,7),false,(263473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[74, 43, 31, 37, 164, 49, 161],⟨areaIndex (0,1,7),true,(13339/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[75, 128, 34, 11, 39, 110],⟨areaIndex (1,3,8),false,(184967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 126, 35, 29, 105, 20],⟨areaIndex (2,8,9),false,(593903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[106, 125, 8, 139, 19, 27, 50],⟨areaIndex (0,5,7),true,(318831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 122, 9, 13, 25, 134, 133],⟨areaIndex (3,4,7),true,(31819/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 126, 18, 129, 44, 45, 11],⟨areaIndex (1,2,8),true,(49659/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(49659/500000)⟩, ⟨areaIndex (3,4,7),true,(31819/250000)⟩, ⟨areaIndex (0,5,7),true,(318831/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(593903/1000000)⟩, ⟨areaIndex (1,3,8),false,(184967/250000)⟩, ⟨areaIndex (0,1,7),true,(13339/100000)⟩,
   ⟨areaIndex (4,5,7),false,(263473/500000)⟩, ⟨areaIndex (3,5,7),false,(38967/62500)⟩, ⟨areaIndex (1,7,8),true,(17541/125000)⟩,
   ⟨areaIndex (1,5,7),true,(58767/250000)⟩, ⟨areaIndex (3,4,7),true,(121451/1000000)⟩, ⟨areaIndex (2,7,9),true,(120233/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[23, 125, 32, 130, 30, 53],⟨areaIndex (0,5,8),true,(5693/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[24, 126, 33, 131, 110, 25],⟨areaIndex (2,8,9),false,(586559/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 129],⟨areaIndex (1,3,5),true,(370089/500000)⟩⟩, .regular ⟨.polynomial 28,[18, 130],⟨areaIndex (2,3,5),true,(351881/500000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 168, 156],⟨areaIndex (0,1,3),true,(31939/100000)⟩⟩, .regular ⟨.polynomial 30,[166, 4, 135],⟨areaIndex (0,4,5),true,(14993/50000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 164, 132],⟨areaIndex (0,5,9),true,(504831/1000000)⟩⟩, .regular ⟨.polynomial 53,[50, 149, 8],⟨areaIndex (2,3,4),true,(318047/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[150, 19, 136],⟨areaIndex (2,4,9),true,(306233/1000000)⟩⟩, .regular ⟨.polynomial 34,[24, 20, 133],⟨areaIndex (2,8,9),true,(63429/200000)⟩⟩,
   .regular ⟨.polynomial 35,[143, 24, 137],⟨areaIndex (3,5,7),true,(77463/250000)⟩⟩, .regular ⟨.polynomial 36,[144, 24, 136],⟨areaIndex (3,5,9),true,(332503/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(332503/1000000)⟩, ⟨areaIndex (3,5,7),true,(77463/250000)⟩, ⟨areaIndex (2,8,9),true,(63429/200000)⟩,
   ⟨areaIndex (2,4,9),true,(306233/1000000)⟩, ⟨areaIndex (2,3,4),true,(318047/1000000)⟩, ⟨areaIndex (0,5,9),true,(504831/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(14993/50000)⟩, ⟨areaIndex (0,1,3),true,(31939/100000)⟩, ⟨areaIndex (2,3,5),true,(351881/500000)⟩,
   ⟨areaIndex (1,3,5),true,(370089/500000)⟩, ⟨areaIndex (2,8,9),false,(586559/1000000)⟩, ⟨areaIndex (0,5,8),true,(5693/50000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[142, 31, 139],⟨areaIndex (4,5,7),true,(141683/500000)⟩⟩, .regular ⟨.polynomial 38,[183, 9, 35, 57, 135],⟨areaIndex (1,2,5),true,(112209/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[184, 5, 180, 169, 135],⟨areaIndex (1,2,4),true,(54589/500000)⟩⟩, .regular ⟨.polynomial 39,[1, 159, 170, 11, 39],⟨areaIndex (1,2,3),true,(108397/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 5, 168, 12, 131],⟨areaIndex (2,3,7),true,(5001/50000)⟩⟩, .regular ⟨.polynomial 41,[11, 142, 10, 147, 40],⟨areaIndex (0,5,8),true,(119727/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 145, 27, 151, 25],⟨areaIndex (1,5,8),true,(2273/15625)⟩⟩, .regular ⟨.polynomial 43,[15, 146, 56, 152, 26],⟨areaIndex (2,5,8),true,(25933/200000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 172, 57, 15, 22, 4, 135],⟨areaIndex (0,2,7),true,(115767/1000000)⟩⟩, .regular ⟨.polynomial 7,[164, 173, 8, 5, 163, 18, 137],⟨areaIndex (2,5,7),true,(167923/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 166, 148, 14, 47, 5, 102],⟨areaIndex (4,7,9),true,(47371/500000)⟩⟩, .regular ⟨.polynomial 55,[156, 14, 148, 15, 11, 56, 43],⟨areaIndex (3,8,9),true,(148713/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(148713/1000000)⟩, ⟨areaIndex (4,7,9),true,(47371/500000)⟩, ⟨areaIndex (2,5,7),true,(167923/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(115767/1000000)⟩, ⟨areaIndex (2,5,8),true,(25933/200000)⟩, ⟨areaIndex (1,5,8),true,(2273/15625)⟩,
   ⟨areaIndex (0,5,8),true,(119727/1000000)⟩, ⟨areaIndex (2,3,7),true,(5001/50000)⟩, ⟨areaIndex (1,2,3),true,(108397/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(54589/500000)⟩, ⟨areaIndex (1,2,5),true,(112209/1000000)⟩, ⟨areaIndex (4,5,7),true,(141683/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[8, 11, 21, 166, 10, 25, 104],⟨areaIndex (1,4,7),true,(62753/500000)⟩⟩, .regular ⟨.polynomial 14,[20, 155, 22, 186, 192, 161, 145],⟨areaIndex (1,4,8),true,(60893/500000)⟩⟩,
   .regular ⟨.polynomial 47,[57, 156, 22, 187, 48, 162, 146],⟨areaIndex (2,4,8),true,(68319/500000)⟩⟩, .regular ⟨.polynomial 48,[15, 188, 20, 163, 190, 157, 147],⟨areaIndex (4,8,9),true,(117957/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[20, 154, 170, 16, 11, 53, 52],⟨areaIndex (3,4,7),true,(64637/500000)⟩⟩, .regular ⟨.polynomial 16,[8, 193, 12],⟨areaIndex (0,2,3),true,(308787/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[191, 12, 160],⟨areaIndex (0,4,5),true,(305727/1000000)⟩⟩, .regular ⟨.polynomial 18,[183, 6, 2],⟨areaIndex (1,3,4),true,(17389/50000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 13, 162],⟨areaIndex (1,4,5),true,(180129/500000)⟩⟩, .regular ⟨.polynomial 50,[16, 175, 4],⟨areaIndex (2,3,4),true,(161147/500000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 14, 164],⟨areaIndex (2,4,5),true,(359303/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 46, 161],⟨areaIndex (2,5,9),true,(95289/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(95289/250000)⟩, ⟨areaIndex (2,4,5),true,(359303/1000000)⟩, ⟨areaIndex (2,3,4),true,(161147/500000)⟩,
   ⟨areaIndex (1,4,5),true,(180129/500000)⟩, ⟨areaIndex (1,3,4),true,(17389/50000)⟩, ⟨areaIndex (0,4,5),true,(305727/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(308787/1000000)⟩, ⟨areaIndex (3,4,7),true,(64637/500000)⟩, ⟨areaIndex (4,8,9),true,(117957/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(68319/500000)⟩, ⟨areaIndex (1,4,8),true,(60893/500000)⟩, ⟨areaIndex (1,4,7),true,(62753/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[169, 12, 161],⟨areaIndex (3,5,9),true,(334713/1000000)⟩⟩, .regular ⟨.polynomial 51,[167, 9, 162],⟨areaIndex (4,5,9),true,(303957/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(696043/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(154711/250000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,2,5),true,(305727/1000000)⟩⟩, .regular ⟨.polynomial 26,[37],⟨areaIndex (3,4,5),false,(148119/500000)⟩⟩,
   .regular ⟨.polynomial 52,[8],⟨areaIndex (2,4,5),false,(338853/500000)⟩⟩, .regular ⟨.polynomial 52,[8],⟨areaIndex (2,3,4),false,(640697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[166, 27, 208, 23, 205, 17, 180],⟨areaIndex (4,7,8),true,(48873/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[164, 175, 27, 206, 40, 13, 42],⟨areaIndex (1,3,8),true,(377711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[165, 176, 28, 207, 51, 21, 55],⟨areaIndex (1,7,8),true,(140483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[166, 177, 29, 208, 17, 13, 43],⟨areaIndex (2,3,8),true,(361373/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(361373/1000000)⟩, ⟨areaIndex (1,7,8),true,(140483/1000000)⟩, ⟨areaIndex (1,3,8),true,(377711/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(48873/500000)⟩, ⟨areaIndex (2,3,4),false,(640697/1000000)⟩, ⟨areaIndex (2,4,5),false,(338853/500000)⟩,
   ⟨areaIndex (3,4,5),false,(148119/500000)⟩, ⟨areaIndex (0,2,5),true,(305727/1000000)⟩, ⟨areaIndex (4,5,9),false,(154711/250000)⟩,
   ⟨areaIndex (2,5,9),false,(696043/1000000)⟩, ⟨areaIndex (4,5,9),true,(303957/1000000)⟩, ⟨areaIndex (3,5,9),true,(334713/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[167, 178, 30, 209, 27, 190, 26],⟨areaIndex (2,7,8),true,(105457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[168, 179, 31, 210, 213, 20, 38],⟨areaIndex (3,7,8),true,(126609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[167, 176, 208, 52, 220, 36, 205],⟨areaIndex (1,2,7),true,(95029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[55, 1, 4, 203, 206, 195, 41],⟨areaIndex (2,7,9),true,(60587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 23, 194, 35, 38, 49, 19],⟨areaIndex (1,5,7),true,(60521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 24, 195, 36, 53, 7, 27],⟨areaIndex (1,7,8),true,(28647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 25, 196, 37, 134, 192],⟨areaIndex (3,5,7),false,(309617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 26, 197, 38, 12, 13],⟨areaIndex (4,5,7),false,(516537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[136, 45, 34, 39, 226, 51, 223],⟨areaIndex (0,1,7),true,(67457/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[137, 190, 37, 9, 41, 172],⟨areaIndex (1,3,8),false,(735973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[167, 35, 6, 200, 17, 27, 51],⟨areaIndex (0,5,7),true,(334783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[57, 183, 7, 10, 25, 195, 194],⟨areaIndex (3,4,7),true,(64677/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(64677/500000)⟩, ⟨areaIndex (0,5,7),true,(334783/1000000)⟩, ⟨areaIndex (1,3,8),false,(735973/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(67457/500000)⟩, ⟨areaIndex (4,5,7),false,(516537/1000000)⟩, ⟨areaIndex (3,5,7),false,(309617/500000)⟩,
   ⟨areaIndex (1,7,8),true,(28647/200000)⟩, ⟨areaIndex (1,5,7),true,(60521/250000)⟩, ⟨areaIndex (2,7,9),true,(60587/500000)⟩,
   ⟨areaIndex (1,2,7),true,(95029/1000000)⟩, ⟨areaIndex (3,7,8),true,(126609/1000000)⟩, ⟨areaIndex (2,7,8),true,(105457/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 187, 10, 193, 56, 38],⟨areaIndex (2,5,8),true,(65457/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 188, 16, 191, 46, 47, 10],⟨areaIndex (1,2,8),true,(100827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[22, 187, 34, 192, 31, 55],⟨areaIndex (0,5,8),true,(12181/100000)⟩⟩, .regular ⟨.polynomial 27,[9, 190],⟨areaIndex (1,3,5),true,(148617/200000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 191],⟨areaIndex (2,3,5),true,(705307/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 229, 217],⟨areaIndex (0,1,3),true,(160457/500000)⟩⟩,
   .regular ⟨.polynomial 30,[227, 3, 196],⟨areaIndex (0,4,5),true,(30781/100000)⟩⟩, .regular ⟨.polynomial 31,[8, 225, 193],⟨areaIndex (0,5,9),true,(520783/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[51, 210, 8],⟨areaIndex (2,3,4),true,(161187/500000)⟩⟩, .regular ⟨.polynomial 58,[42, 8, 199],⟨areaIndex (2,4,5),true,(45069/125000)⟩⟩,
   .regular ⟨.polynomial 32,[212, 18, 47],⟨areaIndex (2,4,9),true,(77229/250000)⟩⟩, .regular ⟨.polynomial 34,[22, 19, 195],⟨areaIndex (2,8,9),true,(319631/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(319631/1000000)⟩, ⟨areaIndex (2,4,9),true,(77229/250000)⟩, ⟨areaIndex (2,4,5),true,(45069/125000)⟩,
   ⟨areaIndex (2,3,4),true,(161187/500000)⟩, ⟨areaIndex (0,5,9),true,(520783/1000000)⟩, ⟨areaIndex (0,4,5),true,(30781/100000)⟩,
   ⟨areaIndex (0,1,3),true,(160457/500000)⟩, ⟨areaIndex (2,3,5),true,(705307/1000000)⟩, ⟨areaIndex (1,3,5),true,(148617/200000)⟩,
   ⟨areaIndex (0,5,8),true,(12181/100000)⟩, ⟨areaIndex (1,2,8),true,(100827/1000000)⟩, ⟨areaIndex (2,5,8),true,(65457/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[205, 22, 199],⟨areaIndex (3,5,7),true,(312609/1000000)⟩⟩, .regular ⟨.polynomial 37,[203, 28, 200],⟨areaIndex (4,5,7),true,(141873/500000)⟩⟩,
   .regular ⟨.polynomial 38,[244, 9, 33, 58, 196],⟨areaIndex (1,2,5),true,(57733/500000)⟩⟩, .regular ⟨.polynomial 1,[245, 4, 241, 230, 196],⟨areaIndex (1,2,4),true,(21923/200000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 220, 231, 11, 37],⟨areaIndex (1,2,3),true,(21933/200000)⟩⟩, .regular ⟨.polynomial 40,[0, 4, 229, 12, 192],⟨areaIndex (2,3,7),true,(100867/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 203, 10, 208, 38],⟨areaIndex (0,5,8),true,(124521/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 206, 26, 212, 24],⟨areaIndex (1,5,8),true,(73979/500000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 207, 58, 213, 25],⟨areaIndex (2,5,8),true,(65573/500000)⟩⟩, .regular ⟨.polynomial 44,[40, 233, 59, 15, 22, 4, 196],⟨areaIndex (0,2,7),true,(120217/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 234, 8, 5, 224, 18, 198],⟨areaIndex (2,5,7),true,(169287/1000000)⟩⟩, .regular ⟨.polynomial 54,[9, 227, 209, 14, 45, 5, 163],⟨areaIndex (4,7,9),true,(95951/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(95951/1000000)⟩, ⟨areaIndex (2,5,7),true,(169287/1000000)⟩, ⟨areaIndex (0,2,7),true,(120217/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(65573/500000)⟩, ⟨areaIndex (1,5,8),true,(73979/500000)⟩, ⟨areaIndex (0,5,8),true,(124521/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(100867/1000000)⟩, ⟨areaIndex (1,2,3),true,(21933/200000)⟩, ⟨areaIndex (1,2,4),true,(21923/200000)⟩,
   ⟨areaIndex (1,2,5),true,(57733/500000)⟩, ⟨areaIndex (4,5,7),true,(141873/500000)⟩, ⟨areaIndex (3,5,7),true,(312609/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 55,[217, 13, 209, 15, 47, 57, 41],⟨areaIndex (3,8,9),true,(77057/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 11, 21, 227, 10, 25, 165],⟨areaIndex (1,4,7),true,(126967/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 216, 22, 247, 253, 222, 206],⟨areaIndex (1,4,8),true,(61127/500000)⟩⟩, .regular ⟨.polynomial 47,[57, 217, 22, 248, 46, 223, 207],⟨areaIndex (2,4,8),true,(139459/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[51, 249, 20, 224, 251, 218, 208],⟨areaIndex (4,8,9),true,(29969/250000)⟩⟩, .regular ⟨.polynomial 56,[20, 215, 231, 52, 11, 51, 50],⟨areaIndex (3,4,7),true,(65921/500000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 254, 12],⟨areaIndex (0,2,3),true,(78521/250000)⟩⟩, .regular ⟨.polynomial 49,[252, 12, 221],⟨areaIndex (0,4,5),true,(310521/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[244, 6, 2],⟨areaIndex (1,3,4),true,(351809/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 13, 223],⟨areaIndex (1,4,5),true,(90803/250000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 236, 4],⟨areaIndex (2,3,4),true,(325709/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 14, 225],⟨areaIndex (2,4,5),true,(72721/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(72721/200000)⟩, ⟨areaIndex (2,3,4),true,(325709/1000000)⟩, ⟨areaIndex (1,4,5),true,(90803/250000)⟩,
   ⟨areaIndex (1,3,4),true,(351809/1000000)⟩, ⟨areaIndex (0,4,5),true,(310521/1000000)⟩, ⟨areaIndex (0,2,3),true,(78521/250000)⟩,
   ⟨areaIndex (3,4,7),true,(65921/500000)⟩, ⟨areaIndex (4,8,9),true,(29969/250000)⟩, ⟨areaIndex (2,4,8),true,(139459/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(61127/500000)⟩, ⟨areaIndex (1,4,7),true,(126967/1000000)⟩, ⟨areaIndex (3,8,9),true,(77057/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[13, 44, 222],⟨areaIndex (2,5,9),true,(383461/1000000)⟩⟩, .regular ⟨.polynomial 21,[230, 12, 222],⟨areaIndex (3,5,9),true,(170057/500000)⟩⟩,
   .regular ⟨.polynomial 51,[228, 9, 223],⟨areaIndex (4,5,9),true,(76469/250000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(127279/200000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(173531/250000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(616539/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (0,2,5),true,(310521/1000000)⟩⟩, .regular ⟨.polynomial 26,[38],⟨areaIndex (3,4,5),false,(294693/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(674291/1000000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(127279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[228, 28, 270, 24, 267, 18, 242],⟨areaIndex (4,7,8),true,(24513/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[226, 237, 28, 268, 41, 14, 43],⟨areaIndex (1,3,8),true,(190013/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(190013/500000)⟩, ⟨areaIndex (4,7,8),true,(24513/250000)⟩, ⟨areaIndex (2,3,4),false,(127279/200000)⟩,
   ⟨areaIndex (2,4,5),false,(674291/1000000)⟩, ⟨areaIndex (3,4,5),false,(294693/1000000)⟩, ⟨areaIndex (0,2,5),true,(310521/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(616539/1000000)⟩, ⟨areaIndex (2,5,9),false,(173531/250000)⟩, ⟨areaIndex (2,4,9),false,(127279/200000)⟩,
   ⟨areaIndex (4,5,9),true,(76469/250000)⟩, ⟨areaIndex (3,5,9),true,(170057/500000)⟩, ⟨areaIndex (2,5,9),true,(383461/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[227, 238, 29, 269, 17, 13, 43],⟨areaIndex (2,3,8),true,(365959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[228, 239, 30, 270, 27, 251, 26],⟨areaIndex (2,7,8),true,(106199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[229, 240, 31, 271, 274, 20, 37],⟨areaIndex (3,7,8),true,(127637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[228, 237, 269, 52, 281, 36, 266],⟨areaIndex (1,2,7),true,(95373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 58, 264, 267, 256, 40],⟨areaIndex (2,7,9),true,(121637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 23, 255, 35, 38, 49, 19],⟨areaIndex (1,5,7),true,(4929/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 24, 256, 36, 52, 6, 27],⟨areaIndex (1,7,8),true,(2266/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 25, 257, 37, 195, 253],⟨areaIndex (3,5,7),false,(307979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 26, 258, 38, 11, 12],⟨areaIndex (4,5,7),false,(102389/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[197, 44, 34, 39, 287, 51, 284],⟨areaIndex (0,1,7),true,(135539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[198, 251, 37, 9, 41, 233],⟨areaIndex (1,3,8),false,(367113/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 35, 6, 261, 16, 27, 51],⟨areaIndex (0,5,7),true,(341247/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(341247/1000000)⟩, ⟨areaIndex (1,3,8),false,(367113/500000)⟩, ⟨areaIndex (0,1,7),true,(135539/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(102389/200000)⟩, ⟨areaIndex (3,5,7),false,(307979/500000)⟩, ⟨areaIndex (1,7,8),true,(2266/15625)⟩,
   ⟨areaIndex (1,5,7),true,(4929/20000)⟩, ⟨areaIndex (2,7,9),true,(121637/1000000)⟩, ⟨areaIndex (1,2,7),true,(95373/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(127637/1000000)⟩, ⟨areaIndex (2,7,8),true,(106199/1000000)⟩, ⟨areaIndex (2,3,8),true,(365959/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 247, 9, 253, 55, 37],⟨areaIndex (2,5,8),true,(132049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 248, 14, 251, 45, 46, 9],⟨areaIndex (1,2,8),true,(6363/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[20, 247, 33, 252, 30, 54],⟨areaIndex (0,5,8),true,(25079/200000)⟩⟩, .regular ⟨.polynomial 27,[8, 250],⟨areaIndex (1,3,5),true,(372437/500000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 251],⟨areaIndex (2,3,5),true,(706049/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 289, 277],⟨areaIndex (0,1,3),true,(321539/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[287, 3, 256],⟨areaIndex (0,4,5),true,(62279/200000)⟩⟩, .regular ⟨.polynomial 31,[7, 285, 253],⟨areaIndex (0,5,9),true,(527247/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[40, 7, 258],⟨areaIndex (2,4,5),true,(91127/250000)⟩⟩, .regular ⟨.polynomial 32,[271, 16, 45],⟨areaIndex (2,4,9),true,(77647/250000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 17, 254],⟨areaIndex (2,8,9),true,(80209/250000)⟩⟩, .regular ⟨.polynomial 35,[264, 20, 258],⟨areaIndex (3,5,7),true,(313637/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(313637/1000000)⟩, ⟨areaIndex (2,8,9),true,(80209/250000)⟩, ⟨areaIndex (2,4,9),true,(77647/250000)⟩,
   ⟨areaIndex (2,4,5),true,(91127/250000)⟩, ⟨areaIndex (0,5,9),true,(527247/1000000)⟩, ⟨areaIndex (0,4,5),true,(62279/200000)⟩,
   ⟨areaIndex (0,1,3),true,(321539/1000000)⟩, ⟨areaIndex (2,3,5),true,(706049/1000000)⟩, ⟨areaIndex (1,3,5),true,(372437/500000)⟩,
   ⟨areaIndex (0,5,8),true,(25079/200000)⟩, ⟨areaIndex (1,2,8),true,(6363/62500)⟩, ⟨areaIndex (2,5,8),true,(132049/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[262, 25, 259],⟨areaIndex (4,5,7),true,(71013/250000)⟩⟩, .regular ⟨.polynomial 38,[303, 8, 30, 56, 255],⟨areaIndex (1,2,5),true,(23323/200000)⟩⟩,
   .regular ⟨.polynomial 1,[304, 4, 300, 289, 255],⟨areaIndex (1,2,4),true,(109887/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 279, 290, 10, 34],⟨areaIndex (1,2,3),true,(55111/500000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 4, 288, 11, 251],⟨areaIndex (2,3,7),true,(101227/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 262, 9, 267, 35],⟨areaIndex (0,5,8),true,(63251/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 265, 24, 271, 22],⟨areaIndex (1,5,8),true,(74837/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 266, 56, 272, 23],⟨areaIndex (2,5,8),true,(66081/500000)⟩⟩,
   .regular ⟨.polynomial 44,[37, 292, 57, 14, 20, 4, 255],⟨areaIndex (0,2,7),true,(30531/250000)⟩⟩, .regular ⟨.polynomial 7,[12, 293, 8, 5, 283, 17, 257],⟨areaIndex (2,5,7),true,(85103/500000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 286, 268, 47, 43, 5, 222],⟨areaIndex (4,7,9),true,(4833/50000)⟩⟩, .regular ⟨.polynomial 55,[276, 13, 268, 48, 45, 55, 38],⟨areaIndex (3,8,9),true,(158103/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(158103/1000000)⟩, ⟨areaIndex (4,7,9),true,(4833/50000)⟩, ⟨areaIndex (2,5,7),true,(85103/500000)⟩,
   ⟨areaIndex (0,2,7),true,(30531/250000)⟩, ⟨areaIndex (2,5,8),true,(66081/500000)⟩, ⟨areaIndex (1,5,8),true,(74837/500000)⟩,
   ⟨areaIndex (0,5,8),true,(63251/500000)⟩, ⟨areaIndex (2,3,7),true,(101227/1000000)⟩, ⟨areaIndex (1,2,3),true,(55111/500000)⟩,
   ⟨areaIndex (1,2,4),true,(109887/1000000)⟩, ⟨areaIndex (1,2,5),true,(23323/200000)⟩, ⟨areaIndex (4,5,7),true,(71013/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 46,[8, 11, 20, 286, 10, 54, 224],⟨areaIndex (1,4,7),true,(63923/500000)⟩⟩, .regular ⟨.polynomial 14,[19, 275, 21, 306, 312, 281, 265],⟨areaIndex (1,4,8),true,(122509/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[55, 276, 21, 307, 43, 282, 266],⟨areaIndex (2,4,8),true,(35151/250000)⟩⟩, .regular ⟨.polynomial 48,[49, 308, 19, 283, 310, 277, 267],⟨areaIndex (4,8,9),true,(12113/100000)⟩⟩,
   .regular ⟨.polynomial 56,[53, 274, 290, 50, 11, 49, 47],⟨areaIndex (3,4,7),true,(26763/200000)⟩⟩, .regular ⟨.polynomial 16,[8, 313, 12],⟨areaIndex (0,2,3),true,(316351/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[311, 12, 280],⟨areaIndex (0,4,5),true,(156251/500000)⟩⟩, .regular ⟨.polynomial 18,[303, 6, 2],⟨areaIndex (1,3,4),true,(354661/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 13, 282],⟨areaIndex (1,4,5),true,(365183/1000000)⟩⟩, .regular ⟨.polynomial 50,[16, 295, 4],⟨areaIndex (2,3,4),true,(164021/500000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 14, 284],⟨areaIndex (2,4,5),true,(182883/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 42, 281],⟨areaIndex (2,5,9),true,(384843/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(384843/1000000)⟩, ⟨areaIndex (2,4,5),true,(182883/500000)⟩, ⟨areaIndex (2,3,4),true,(164021/500000)⟩,
   ⟨areaIndex (1,4,5),true,(365183/1000000)⟩, ⟨areaIndex (1,3,4),true,(354661/1000000)⟩, ⟨areaIndex (0,4,5),true,(156251/500000)⟩,
   ⟨areaIndex (0,2,3),true,(316351/1000000)⟩, ⟨areaIndex (3,4,7),true,(26763/200000)⟩, ⟨areaIndex (4,8,9),true,(12113/100000)⟩,
   ⟨areaIndex (2,4,8),true,(35151/250000)⟩, ⟨areaIndex (1,4,8),true,(122509/1000000)⟩, ⟨areaIndex (1,4,7),true,(63923/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[289, 12, 281],⟨areaIndex (3,5,9),true,(344103/1000000)⟩⟩, .regular ⟨.polynomial 51,[287, 9, 282],⟨areaIndex (4,5,9),true,(30713/100000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(317117/500000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(69287/100000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(615157/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (0,2,5),true,(156251/500000)⟩⟩,
   .regular ⟨.polynomial 26,[37],⟨areaIndex (3,4,5),false,(293951/1000000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(335979/500000)⟩⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(317117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[287, 28, 329, 24, 326, 18, 301],⟨areaIndex (4,7,8),true,(98177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[285, 296, 28, 327, 40, 14, 42],⟨areaIndex (1,3,8),true,(381269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[286, 297, 29, 328, 17, 13, 42],⟨areaIndex (2,3,8),true,(184037/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(184037/500000)⟩, ⟨areaIndex (1,3,8),true,(381269/1000000)⟩, ⟨areaIndex (4,7,8),true,(98177/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(317117/500000)⟩, ⟨areaIndex (2,4,5),false,(335979/500000)⟩, ⟨areaIndex (3,4,5),false,(293951/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(156251/500000)⟩, ⟨areaIndex (4,5,9),false,(615157/1000000)⟩, ⟨areaIndex (2,5,9),false,(69287/100000)⟩,
   ⟨areaIndex (2,4,9),false,(317117/500000)⟩, ⟨areaIndex (4,5,9),true,(30713/100000)⟩, ⟨areaIndex (3,5,9),true,(344103/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[287, 298, 30, 329, 27, 310, 26],⟨areaIndex (2,7,8),true,(106559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[288, 299, 31, 330, 333, 20, 37],⟨areaIndex (3,7,8),true,(16027/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[287, 296, 328, 50, 340, 36, 325],⟨areaIndex (1,2,7),true,(19099/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[52, 1, 56, 323, 326, 315, 40],⟨areaIndex (2,7,9),true,(60929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 23, 314, 35, 38, 48, 19],⟨areaIndex (1,5,7),true,(248411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 24, 315, 36, 51, 6, 27],⟨areaIndex (1,7,8),true,(14609/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 25, 316, 37, 254, 312],⟨areaIndex (3,5,7),false,(614399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 26, 317, 38, 11, 12],⟨areaIndex (4,5,7),false,(254641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[256, 44, 34, 39, 346, 50, 343],⟨areaIndex (0,1,7),true,(135887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[257, 310, 37, 9, 41, 292],⟨areaIndex (1,3,8),false,(36653/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 35, 6, 320, 16, 27, 50],⟨areaIndex (0,5,7),true,(34399/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 306, 9, 312, 55, 6],⟨areaIndex (1,5,8),true,(150351/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(150351/1000000)⟩, ⟨areaIndex (0,5,7),true,(34399/100000)⟩, ⟨areaIndex (1,3,8),false,(36653/50000)⟩,
   ⟨areaIndex (0,1,7),true,(135887/1000000)⟩, ⟨areaIndex (4,5,7),false,(254641/500000)⟩, ⟨areaIndex (3,5,7),false,(614399/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(14609/100000)⟩, ⟨areaIndex (1,5,7),true,(248411/1000000)⟩, ⟨areaIndex (2,7,9),true,(60929/500000)⟩,
   ⟨areaIndex (1,2,7),true,(19099/200000)⟩, ⟨areaIndex (3,7,8),true,(16027/125000)⟩, ⟨areaIndex (2,7,8),true,(106559/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 307, 10, 313, 55, 38],⟨areaIndex (2,5,8),true,(33159/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 308, 15, 311, 46, 47, 10],⟨areaIndex (1,2,8),true,(51097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[21, 307, 34, 312, 31, 54],⟨areaIndex (0,5,8),true,(63477/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 310],⟨areaIndex (1,3,5),true,(37297/50000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 311],⟨areaIndex (2,3,5),true,(706409/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 349, 337],⟨areaIndex (0,1,3),true,(321887/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[347, 3, 316],⟨areaIndex (0,4,5),true,(156477/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 345, 313],⟨areaIndex (0,5,9),true,(52999/100000)⟩⟩,
   .regular ⟨.polynomial 59,[42, 8, 318],⟨areaIndex (1,4,5),true,(18293/50000)⟩⟩, .regular ⟨.polynomial 58,[42, 8, 319],⟨areaIndex (2,4,5),true,(2289/6250)⟩⟩,
   .regular ⟨.polynomial 32,[332, 18, 47],⟨areaIndex (2,4,9),true,(155759/500000)⟩⟩, .regular ⟨.polynomial 34,[22, 19, 315],⟨areaIndex (2,8,9),true,(321417/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(321417/1000000)⟩, ⟨areaIndex (2,4,9),true,(155759/500000)⟩, ⟨areaIndex (2,4,5),true,(2289/6250)⟩,
   ⟨areaIndex (1,4,5),true,(18293/50000)⟩, ⟨areaIndex (0,5,9),true,(52999/100000)⟩, ⟨areaIndex (0,4,5),true,(156477/500000)⟩,
   ⟨areaIndex (0,1,3),true,(321887/1000000)⟩, ⟨areaIndex (2,3,5),true,(706409/1000000)⟩, ⟨areaIndex (1,3,5),true,(37297/50000)⟩,
   ⟨areaIndex (0,5,8),true,(63477/500000)⟩, ⟨areaIndex (1,2,8),true,(51097/500000)⟩, ⟨areaIndex (2,5,8),true,(33159/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[325, 22, 319],⟨areaIndex (3,5,7),true,(39277/125000)⟩⟩, .regular ⟨.polynomial 37,[323, 27, 320],⟨areaIndex (4,5,7),true,(284177/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 5, 361, 42, 309],⟨areaIndex (0,1,4),true,(30449/200000)⟩⟩, .regular ⟨.polynomial 38,[365, 10, 33, 59, 317],⟨areaIndex (1,2,5),true,(14639/125000)⟩⟩,
   .regular ⟨.polynomial 1,[366, 5, 362, 351, 317],⟨areaIndex (1,2,4),true,(110039/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 341, 352, 12, 37],⟨areaIndex (1,2,3),true,(13817/125000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 5, 350, 13, 313],⟨areaIndex (2,3,7),true,(4057/40000)⟩⟩, .regular ⟨.polynomial 41,[12, 324, 11, 329, 38],⟨areaIndex (0,5,8),true,(127437/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 327, 27, 333, 25],⟨areaIndex (1,5,8),true,(9407/62500)⟩⟩, .regular ⟨.polynomial 43,[16, 328, 59, 334, 26],⟨areaIndex (2,5,8),true,(13269/100000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 354, 60, 16, 23, 4, 317],⟨areaIndex (0,2,7),true,(61541/500000)⟩⟩, .regular ⟨.polynomial 7,[13, 355, 9, 5, 345, 19, 319],⟨areaIndex (2,5,7),true,(34133/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(34133/200000)⟩, ⟨areaIndex (0,2,7),true,(61541/500000)⟩, ⟨areaIndex (2,5,8),true,(13269/100000)⟩,
   ⟨areaIndex (1,5,8),true,(9407/62500)⟩, ⟨areaIndex (0,5,8),true,(127437/1000000)⟩, ⟨areaIndex (2,3,7),true,(4057/40000)⟩,
   ⟨areaIndex (1,2,3),true,(13817/125000)⟩, ⟨areaIndex (1,2,4),true,(110039/1000000)⟩, ⟨areaIndex (1,2,5),true,(14639/125000)⟩,
   ⟨areaIndex (0,1,4),true,(30449/200000)⟩, ⟨areaIndex (4,5,7),true,(284177/1000000)⟩, ⟨areaIndex (3,5,7),true,(39277/125000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 54,[10, 348, 330, 50, 46, 5, 284],⟨areaIndex (4,7,9),true,(97119/1000000)⟩⟩, .regular ⟨.polynomial 55,[338, 14, 330, 51, 48, 58, 41],⟨areaIndex (3,8,9),true,(160517/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 12, 22, 348, 10, 57, 286],⟨areaIndex (1,4,7),true,(32099/250000)⟩⟩, .regular ⟨.polynomial 14,[21, 337, 23, 368, 374, 343, 327],⟨areaIndex (1,4,8),true,(122659/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[58, 338, 23, 369, 46, 344, 328],⟨areaIndex (2,4,8),true,(14109/100000)⟩⟩, .regular ⟨.polynomial 48,[52, 370, 21, 345, 372, 339, 329],⟨areaIndex (4,8,9),true,(121841/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[56, 336, 352, 53, 11, 52, 50],⟨areaIndex (3,4,7),true,(135177/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 375, 12],⟨areaIndex (0,2,3),true,(317507/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[373, 12, 342],⟨areaIndex (0,4,5),true,(313437/1000000)⟩⟩, .regular ⟨.polynomial 18,[365, 6, 2],⟨areaIndex (1,3,4),true,(356573/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 13, 344],⟨areaIndex (1,4,5),true,(366171/1000000)⟩⟩, .regular ⟨.polynomial 50,[16, 357, 4],⟨areaIndex (2,3,4),true,(164801/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(164801/500000)⟩, ⟨areaIndex (1,4,5),true,(366171/1000000)⟩, ⟨areaIndex (1,3,4),true,(356573/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(313437/1000000)⟩, ⟨areaIndex (0,2,3),true,(317507/1000000)⟩, ⟨areaIndex (3,4,7),true,(135177/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(121841/1000000)⟩, ⟨areaIndex (2,4,8),true,(14109/100000)⟩, ⟨areaIndex (1,4,8),true,(122659/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(32099/250000)⟩, ⟨areaIndex (3,8,9),true,(160517/1000000)⟩, ⟨areaIndex (4,7,9),true,(97119/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 57,[7, 14, 346],⟨areaIndex (2,4,5),true,(18339/50000)⟩⟩, .regular ⟨.polynomial 20,[13, 45, 343],⟨areaIndex (2,5,9),true,(385523/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[351, 12, 343],⟨areaIndex (3,5,9),true,(346517/1000000)⟩⟩, .regular ⟨.polynomial 51,[349, 9, 344],⟨areaIndex (4,5,9),true,(307841/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(31661/50000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(692159/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(614477/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (0,2,5),true,(313437/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[39],⟨areaIndex (3,4,5),false,(293591/1000000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(335199/500000)⟩⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(31661/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[349, 28, 391, 24, 388, 18, 363],⟨areaIndex (4,7,8),true,(9823/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(9823/100000)⟩, ⟨areaIndex (2,3,4),false,(31661/50000)⟩, ⟨areaIndex (2,4,5),false,(335199/500000)⟩,
   ⟨areaIndex (3,4,5),false,(293591/1000000)⟩, ⟨areaIndex (0,2,5),true,(313437/1000000)⟩, ⟨areaIndex (4,5,9),false,(614477/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(692159/1000000)⟩, ⟨areaIndex (2,4,9),false,(31661/50000)⟩, ⟨areaIndex (4,5,9),true,(307841/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(346517/1000000)⟩, ⟨areaIndex (2,5,9),true,(385523/1000000)⟩, ⟨areaIndex (2,4,5),true,(18339/50000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[347, 358, 28, 389, 42, 14, 44],⟨areaIndex (1,3,8),true,(15281/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[348, 359, 29, 390, 17, 13, 44],⟨areaIndex (2,3,8),true,(184607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[349, 360, 30, 391, 27, 372, 26],⟨areaIndex (2,7,8),true,(5337/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[350, 361, 31, 392, 395, 20, 38],⟨areaIndex (3,7,8),true,(6429/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[349, 358, 390, 53, 402, 36, 387],⟨areaIndex (1,2,7),true,(95547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[55, 1, 59, 385, 388, 377, 41],⟨areaIndex (2,7,9),true,(60989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 23, 376, 35, 404, 48, 39],⟨areaIndex (0,1,7),true,(27221/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 24, 377, 36, 39, 51, 20],⟨areaIndex (1,5,7),true,(249359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 25, 378, 37, 54, 7, 28],⟨areaIndex (1,7,8),true,(14657/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 26, 379, 38, 317, 375],⟨areaIndex (3,5,7),false,(613617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 27, 380, 39, 12, 13],⟨areaIndex (4,5,7),false,(253839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[319, 372, 37, 9, 41, 354],⟨areaIndex (1,3,8),false,(183113/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(183113/250000)⟩, ⟨areaIndex (4,5,7),false,(253839/500000)⟩, ⟨areaIndex (3,5,7),false,(613617/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(14657/100000)⟩, ⟨areaIndex (1,5,7),true,(249359/1000000)⟩, ⟨areaIndex (0,1,7),true,(27221/200000)⟩,
   ⟨areaIndex (2,7,9),true,(60989/500000)⟩, ⟨areaIndex (1,2,7),true,(95547/1000000)⟩, ⟨areaIndex (3,7,8),true,(6429/50000)⟩,
   ⟨areaIndex (2,7,8),true,(5337/50000)⟩, ⟨areaIndex (2,3,8),true,(184607/500000)⟩, ⟨areaIndex (1,3,8),true,(15281/40000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 35, 6, 382, 16, 27, 52],⟨areaIndex (0,5,7),true,(345241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 368, 9, 374, 57, 5],⟨areaIndex (1,5,8),true,(150847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 369, 10, 375, 57, 38],⟨areaIndex (2,5,8),true,(132929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 370, 15, 373, 46, 47, 10],⟨areaIndex (1,2,8),true,(51187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[21, 369, 34, 374, 31, 56],⟨areaIndex (0,5,8),true,(127651/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 372],⟨areaIndex (1,3,5),true,(37321/50000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 373],⟨areaIndex (2,3,5),true,(70659/100000)⟩⟩, .regular ⟨.polynomial 29,[12, 411, 399],⟨areaIndex (0,1,3),true,(64421/200000)⟩⟩,
   .regular ⟨.polynomial 30,[409, 3, 378],⟨areaIndex (0,4,5),true,(313651/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 407, 375],⟨areaIndex (0,5,9),true,(531241/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[42, 8, 380],⟨areaIndex (1,4,5),true,(183253/500000)⟩⟩, .regular ⟨.polynomial 58,[42, 8, 381],⟨areaIndex (2,4,5),true,(367019/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(367019/1000000)⟩, ⟨areaIndex (1,4,5),true,(183253/500000)⟩, ⟨areaIndex (0,5,9),true,(531241/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(313651/1000000)⟩, ⟨areaIndex (0,1,3),true,(64421/200000)⟩, ⟨areaIndex (2,3,5),true,(70659/100000)⟩,
   ⟨areaIndex (1,3,5),true,(37321/50000)⟩, ⟨areaIndex (0,5,8),true,(127651/1000000)⟩, ⟨areaIndex (1,2,8),true,(51187/500000)⟩,
   ⟨areaIndex (2,5,8),true,(132929/1000000)⟩, ⟨areaIndex (1,5,8),true,(150847/1000000)⟩, ⟨areaIndex (0,5,7),true,(345241/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[394, 18, 47],⟨areaIndex (2,4,9),true,(312097/1000000)⟩⟩, .regular ⟨.polynomial 34,[22, 19, 377],⟨areaIndex (2,8,9),true,(160859/500000)⟩⟩,
   .regular ⟨.polynomial 35,[387, 22, 381],⟨areaIndex (3,5,7),true,(15729/50000)⟩⟩, .regular ⟨.polynomial 37,[385, 27, 382],⟨areaIndex (4,5,7),true,(28423/100000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 5, 423, 42, 371],⟨areaIndex (0,1,4),true,(30543/200000)⟩⟩, .regular ⟨.polynomial 38,[427, 10, 33, 59, 379],⟨areaIndex (1,2,5),true,(117367/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[428, 5, 424, 413, 379],⟨areaIndex (1,2,4),true,(110133/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 403, 414, 12, 37],⟨areaIndex (1,2,3),true,(27677/250000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 5, 412, 13, 375],⟨areaIndex (2,3,7),true,(101537/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 386, 11, 391, 38],⟨areaIndex (0,5,8),true,(1998/15625)⟩⟩,
   .regular ⟨.polynomial 42,[16, 389, 26, 395, 24],⟨areaIndex (1,5,8),true,(3773/25000)⟩⟩, .regular ⟨.polynomial 43,[16, 390, 59, 396, 25],⟨areaIndex (2,5,8),true,(132957/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(132957/1000000)⟩, ⟨areaIndex (1,5,8),true,(3773/25000)⟩, ⟨areaIndex (0,5,8),true,(1998/15625)⟩,
   ⟨areaIndex (2,3,7),true,(101537/1000000)⟩, ⟨areaIndex (1,2,3),true,(27677/250000)⟩, ⟨areaIndex (1,2,4),true,(110133/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(117367/1000000)⟩, ⟨areaIndex (0,1,4),true,(30543/200000)⟩, ⟨areaIndex (4,5,7),true,(28423/100000)⟩,
   ⟨areaIndex (3,5,7),true,(15729/50000)⟩, ⟨areaIndex (2,8,9),true,(160859/500000)⟩, ⟨areaIndex (2,4,9),true,(312097/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[40, 416, 60, 16, 23, 4, 379],⟨areaIndex (0,2,7),true,(123557/1000000)⟩⟩, .regular ⟨.polynomial 7,[13, 417, 9, 5, 407, 19, 381],⟨areaIndex (2,5,7),true,(170883/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 410, 392, 50, 46, 5, 346],⟨areaIndex (4,7,9),true,(48701/500000)⟩⟩, .regular ⟨.polynomial 55,[400, 14, 392, 51, 48, 58, 41],⟨areaIndex (3,8,9),true,(32389/200000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 12, 22, 410, 10, 57, 348],⟨areaIndex (1,4,7),true,(128719/1000000)⟩⟩, .regular ⟨.polynomial 14,[21, 399, 23, 430, 436, 405, 389],⟨areaIndex (1,4,8),true,(30683/250000)⟩⟩,
   .regular ⟨.polynomial 47,[58, 400, 23, 431, 46, 406, 390],⟨areaIndex (2,4,8),true,(141331/1000000)⟩⟩, .regular ⟨.polynomial 48,[52, 432, 21, 407, 434, 401, 391],⟨areaIndex (4,8,9),true,(122229/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[56, 398, 414, 53, 11, 52, 50],⟨areaIndex (3,4,7),true,(136003/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 437, 12],⟨areaIndex (0,2,3),true,(159047/500000)⟩⟩,
   .regular ⟨.polynomial 49,[435, 12, 404],⟨areaIndex (0,4,5),true,(19617/62500)⟩⟩, .regular ⟨.polynomial 18,[427, 6, 2],⟨areaIndex (1,3,4),true,(178861/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(178861/500000)⟩, ⟨areaIndex (0,4,5),true,(19617/62500)⟩, ⟨areaIndex (0,2,3),true,(159047/500000)⟩,
   ⟨areaIndex (3,4,7),true,(136003/1000000)⟩, ⟨areaIndex (4,8,9),true,(122229/1000000)⟩, ⟨areaIndex (2,4,8),true,(141331/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(30683/250000)⟩, ⟨areaIndex (1,4,7),true,(128719/1000000)⟩, ⟨areaIndex (3,8,9),true,(32389/200000)⟩,
   ⟨areaIndex (4,7,9),true,(48701/500000)⟩, ⟨areaIndex (2,5,7),true,(170883/1000000)⟩, ⟨areaIndex (0,2,7),true,(123557/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 19,[6, 13, 406],⟨areaIndex (1,4,5),true,(91663/250000)⟩⟩, .regular ⟨.polynomial 50,[16, 419, 4],⟨areaIndex (2,3,4),true,(16527/50000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 14, 408],⟨areaIndex (2,4,5),true,(45911/125000)⟩⟩, .regular ⟨.polynomial 20,[13, 45, 405],⟨areaIndex (2,5,9),true,(385861/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[413, 12, 405],⟨areaIndex (3,5,9),true,(69589/200000)⟩⟩, .regular ⟨.polynomial 51,[411, 9, 406],⟨areaIndex (4,5,9),true,(308229/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(79089/125000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(691771/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(614139/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (0,2,5),true,(19617/62500)⟩⟩,
   .regular ⟨.polynomial 26,[39],⟨areaIndex (3,4,5),false,(29341/100000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(33473/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(33473/50000)⟩, ⟨areaIndex (3,4,5),false,(29341/100000)⟩, ⟨areaIndex (0,2,5),true,(19617/62500)⟩,
   ⟨areaIndex (4,5,9),false,(614139/1000000)⟩, ⟨areaIndex (2,5,9),false,(691771/1000000)⟩, ⟨areaIndex (2,4,9),false,(79089/125000)⟩,
   ⟨areaIndex (4,5,9),true,(308229/1000000)⟩, ⟨areaIndex (3,5,9),true,(69589/200000)⟩, ⟨areaIndex (2,5,9),true,(385861/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(45911/125000)⟩, ⟨areaIndex (2,3,4),true,(16527/50000)⟩, ⟨areaIndex (1,4,5),true,(91663/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(79089/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[411, 28, 453, 24, 450, 18, 425],⟨areaIndex (4,7,8),true,(6141/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[409, 420, 28, 451, 42, 14, 44],⟨areaIndex (1,3,8),true,(19123/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[410, 421, 29, 452, 17, 13, 44],⟨areaIndex (2,3,8),true,(184909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[411, 422, 30, 453, 27, 434, 26],⟨areaIndex (2,7,8),true,(26707/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[412, 423, 31, 454, 457, 20, 38],⟨areaIndex (3,7,8),true,(128797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[411, 420, 452, 53, 464, 36, 449],⟨areaIndex (1,2,7),true,(47787/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[55, 1, 58, 447, 450, 439, 41],⟨areaIndex (2,7,9),true,(3051/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 23, 438, 35, 466, 48, 39],⟨areaIndex (0,1,7),true,(68129/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 24, 439, 36, 39, 51, 20],⟨areaIndex (1,5,7),true,(124917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 25, 440, 37, 54, 7, 28],⟨areaIndex (1,7,8),true,(146809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 26, 441, 38, 379, 437],⟨areaIndex (3,5,7),false,(122641/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(122641/200000)⟩, ⟨areaIndex (1,7,8),true,(146809/1000000)⟩, ⟨areaIndex (1,5,7),true,(124917/500000)⟩,
   ⟨areaIndex (0,1,7),true,(68129/500000)⟩, ⟨areaIndex (2,7,9),true,(3051/25000)⟩, ⟨areaIndex (1,2,7),true,(47787/500000)⟩,
   ⟨areaIndex (3,7,8),true,(128797/1000000)⟩, ⟨areaIndex (2,7,8),true,(26707/250000)⟩, ⟨areaIndex (2,3,8),true,(184909/500000)⟩,
   ⟨areaIndex (1,3,8),true,(19123/50000)⟩, ⟨areaIndex (4,7,8),true,(6141/62500)⟩, ⟨areaIndex (2,3,4),false,(79089/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 27, 442, 39, 12, 13],⟨areaIndex (4,5,7),false,(7918/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[381, 434, 37, 9, 41, 416],⟨areaIndex (1,3,8),false,(366071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 35, 6, 444, 16, 27, 52],⟨areaIndex (0,5,7),true,(172911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 430, 9, 436, 57, 5],⟨areaIndex (1,5,8),true,(75547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 431, 10, 437, 57, 38],⟨areaIndex (2,5,8),true,(133079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 432, 15, 435, 46, 47, 10],⟨areaIndex (1,2,8),true,(102471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[21, 431, 34, 436, 31, 56],⟨areaIndex (0,5,8),true,(15997/125000)⟩⟩, .regular ⟨.polynomial 27,[8, 434],⟨areaIndex (1,3,5),true,(746659/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 435],⟨areaIndex (2,3,5),true,(353339/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 473, 461],⟨areaIndex (0,1,3),true,(161129/500000)⟩⟩,
   .regular ⟨.polynomial 30,[471, 3, 440],⟨areaIndex (0,4,5),true,(39247/125000)⟩⟩, .regular ⟨.polynomial 31,[8, 469, 437],⟨areaIndex (0,5,9),true,(265911/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(265911/500000)⟩, ⟨areaIndex (0,4,5),true,(39247/125000)⟩, ⟨areaIndex (0,1,3),true,(161129/500000)⟩,
   ⟨areaIndex (2,3,5),true,(353339/500000)⟩, ⟨areaIndex (1,3,5),true,(746659/1000000)⟩, ⟨areaIndex (0,5,8),true,(15997/125000)⟩,
   ⟨areaIndex (1,2,8),true,(102471/1000000)⟩, ⟨areaIndex (2,5,8),true,(133079/1000000)⟩, ⟨areaIndex (1,5,8),true,(75547/500000)⟩,
   ⟨areaIndex (0,5,7),true,(172911/500000)⟩, ⟨areaIndex (1,3,8),false,(366071/500000)⟩, ⟨areaIndex (4,5,7),false,(7918/15625)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 59,[42, 8, 442],⟨areaIndex (1,4,5),true,(183413/500000)⟩⟩, .regular ⟨.polynomial 58,[42, 8, 443],⟨areaIndex (2,4,5),true,(36741/100000)⟩⟩,
   .regular ⟨.polynomial 32,[456, 18, 47],⟨areaIndex (2,4,9),true,(156221/500000)⟩⟩, .regular ⟨.polynomial 34,[22, 19, 439],⟨areaIndex (2,8,9),true,(80467/250000)⟩⟩,
   .regular ⟨.polynomial 35,[449, 22, 443],⟨areaIndex (3,5,7),true,(314797/1000000)⟩⟩, .regular ⟨.polynomial 37,[447, 27, 444],⟨areaIndex (4,5,7),true,(8883/31250)⟩⟩,
   .regular ⟨.polynomial 60,[8, 5, 485, 42, 433],⟨areaIndex (0,1,4),true,(19123/125000)⟩⟩, .regular ⟨.polynomial 38,[489, 10, 33, 59, 441],⟨areaIndex (1,2,5),true,(14687/125000)⟩⟩,
   .regular ⟨.polynomial 1,[490, 5, 486, 475, 441],⟨areaIndex (1,2,4),true,(110189/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 465, 476, 12, 37],⟨areaIndex (1,2,3),true,(110799/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 5, 474, 13, 437],⟨areaIndex (2,3,7),true,(50799/500000)⟩⟩, .regular ⟨.polynomial 41,[12, 448, 11, 453, 38],⟨areaIndex (0,5,8),true,(1601/12500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(1601/12500)⟩, ⟨areaIndex (2,3,7),true,(50799/500000)⟩, ⟨areaIndex (1,2,3),true,(110799/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(110189/1000000)⟩, ⟨areaIndex (1,2,5),true,(14687/125000)⟩, ⟨areaIndex (0,1,4),true,(19123/125000)⟩,
   ⟨areaIndex (4,5,7),true,(8883/31250)⟩, ⟨areaIndex (3,5,7),true,(314797/1000000)⟩, ⟨areaIndex (2,8,9),true,(80467/250000)⟩,
   ⟨areaIndex (2,4,9),true,(156221/500000)⟩, ⟨areaIndex (2,4,5),true,(36741/100000)⟩, ⟨areaIndex (1,4,5),true,(183413/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 43,[15, 451, 58, 457, 24],⟨areaIndex (2,5,8),true,(33273/250000)⟩⟩, .regular ⟨.polynomial 44,[39, 477, 59, 15, 22, 3, 440],⟨areaIndex (0,2,7),true,(7737/62500)⟩⟩,
   .regular ⟨.polynomial 7,[12, 478, 8, 4, 468, 18, 442],⟨areaIndex (2,5,7),true,(170993/1000000)⟩⟩, .regular ⟨.polynomial 54,[9, 471, 453, 49, 45, 4, 407],⟨areaIndex (4,7,9),true,(19513/200000)⟩⟩,
   .regular ⟨.polynomial 55,[461, 13, 453, 50, 47, 57, 40],⟨areaIndex (3,8,9),true,(162777/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 11, 21, 471, 9, 56, 409],⟨areaIndex (1,4,7),true,(64451/500000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 460, 22, 491, 497, 466, 450],⟨areaIndex (1,4,8),true,(61387/500000)⟩⟩, .regular ⟨.polynomial 47,[57, 461, 22, 492, 45, 467, 451],⟨areaIndex (2,4,8),true,(17681/125000)⟩⟩,
   .regular ⟨.polynomial 48,[51, 493, 20, 468, 495, 462, 452],⟨areaIndex (4,8,9),true,(122441/1000000)⟩⟩, .regular ⟨.polynomial 56,[55, 459, 475, 52, 10, 51, 49],⟨areaIndex (3,4,7),true,(68241/500000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 498, 11],⟨areaIndex (0,2,3),true,(31839/100000)⟩⟩, .regular ⟨.polynomial 49,[496, 11, 465],⟨areaIndex (0,4,5),true,(1963/6250)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(1963/6250)⟩, ⟨areaIndex (0,2,3),true,(31839/100000)⟩, ⟨areaIndex (3,4,7),true,(68241/500000)⟩,
   ⟨areaIndex (4,8,9),true,(122441/1000000)⟩, ⟨areaIndex (2,4,8),true,(17681/125000)⟩, ⟨areaIndex (1,4,8),true,(61387/500000)⟩,
   ⟨areaIndex (1,4,7),true,(64451/500000)⟩, ⟨areaIndex (3,8,9),true,(162777/1000000)⟩, ⟨areaIndex (4,7,9),true,(19513/200000)⟩,
   ⟨areaIndex (2,5,7),true,(170993/1000000)⟩, ⟨areaIndex (0,2,7),true,(7737/62500)⟩, ⟨areaIndex (2,5,8),true,(33273/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 18,[488, 6, 2],⟨areaIndex (1,3,4),true,(22399/62500)⟩⟩, .regular ⟨.polynomial 50,[14, 479, 3],⟨areaIndex (2,3,4),true,(8277/25000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 13, 468],⟨areaIndex (2,4,5),true,(18377/50000)⟩⟩, .regular ⟨.polynomial 20,[12, 43, 465],⟨areaIndex (2,5,9),true,(386033/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[473, 11, 465],⟨areaIndex (3,5,9),true,(348777/1000000)⟩⟩, .regular ⟨.polynomial 51,[471, 8, 466],⟨areaIndex (4,5,9),true,(308441/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(31623/50000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(691559/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(613967/1000000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (0,2,5),true,(1963/6250)⟩⟩,
   .regular ⟨.polynomial 26,[37],⟨areaIndex (3,4,5),false,(146661/500000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(16723/25000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(16723/25000)⟩, ⟨areaIndex (3,4,5),false,(146661/500000)⟩, ⟨areaIndex (0,2,5),true,(1963/6250)⟩,
   ⟨areaIndex (4,5,9),false,(613967/1000000)⟩, ⟨areaIndex (2,5,9),false,(691559/1000000)⟩, ⟨areaIndex (2,4,9),false,(31623/50000)⟩,
   ⟨areaIndex (4,5,9),true,(308441/1000000)⟩, ⟨areaIndex (3,5,9),true,(348777/1000000)⟩, ⟨areaIndex (2,5,9),true,(386033/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(18377/50000)⟩, ⟨areaIndex (2,3,4),true,(8277/25000)⟩, ⟨areaIndex (1,3,4),true,(22399/62500)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(31623/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[471, 26, 513, 23, 510, 17, 485],⟨areaIndex (4,7,8),true,(98269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[469, 480, 26, 511, 40, 13, 42],⟨areaIndex (1,3,8),true,(95681/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[470, 481, 27, 512, 16, 13, 42],⟨areaIndex (2,3,8),true,(185067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[471, 482, 28, 513, 26, 494, 25],⟨areaIndex (2,7,8),true,(13359/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[472, 483, 29, 514, 517, 19, 36],⟨areaIndex (3,7,8),true,(128921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[471, 480, 512, 51, 524, 34, 509],⟨areaIndex (1,2,7),true,(23897/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[53, 1, 56, 507, 510, 499, 39],⟨areaIndex (2,7,9),true,(122071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 22, 498, 33, 526, 46, 37],⟨areaIndex (0,1,7),true,(136347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 23, 499, 34, 51, 6, 26],⟨areaIndex (1,7,8),true,(73471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 24, 500, 35, 438, 496],⟨areaIndex (3,5,7),false,(612991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 25, 501, 36, 11, 12],⟨areaIndex (4,5,7),false,(126559/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(126559/250000)⟩, ⟨areaIndex (3,5,7),false,(612991/1000000)⟩, ⟨areaIndex (1,7,8),true,(73471/500000)⟩,
   ⟨areaIndex (0,1,7),true,(136347/1000000)⟩, ⟨areaIndex (2,7,9),true,(122071/1000000)⟩, ⟨areaIndex (1,2,7),true,(23897/250000)⟩,
   ⟨areaIndex (3,7,8),true,(128921/1000000)⟩, ⟨areaIndex (2,7,8),true,(13359/125000)⟩, ⟨areaIndex (2,3,8),true,(185067/500000)⟩,
   ⟨areaIndex (1,3,8),true,(95681/250000)⟩, ⟨areaIndex (4,7,8),true,(98269/1000000)⟩, ⟨areaIndex (2,3,4),false,(31623/50000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[440, 493, 35, 8, 38, 475],⟨areaIndex (1,3,8),false,(365993/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[18, 33, 5, 503, 15, 25, 49],⟨areaIndex (0,5,7),true,(346097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 489, 8, 495, 53, 35],⟨areaIndex (2,5,8),true,(26631/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 490, 13, 493, 42, 43, 8],⟨areaIndex (1,2,8),true,(102523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[19, 489, 31, 494, 28, 52],⟨areaIndex (0,5,8),true,(32033/250000)⟩⟩, .regular ⟨.polynomial 27,[7, 492],⟨areaIndex (1,3,5),true,(93349/125000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 493],⟨areaIndex (2,3,5),true,(353361/500000)⟩⟩, .regular ⟨.polynomial 29,[10, 531, 519],⟨areaIndex (0,1,3),true,(322347/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[529, 3, 498],⟨areaIndex (0,4,5),true,(78533/250000)⟩⟩, .regular ⟨.polynomial 31,[7, 527, 495],⟨areaIndex (0,5,9),true,(532097/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[38, 7, 500],⟨areaIndex (2,4,5),true,(367603/1000000)⟩⟩, .regular ⟨.polynomial 32,[513, 15, 43],⟨areaIndex (2,4,9),true,(78159/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(78159/250000)⟩, ⟨areaIndex (2,4,5),true,(367603/1000000)⟩, ⟨areaIndex (0,5,9),true,(532097/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(78533/250000)⟩, ⟨areaIndex (0,1,3),true,(322347/1000000)⟩, ⟨areaIndex (2,3,5),true,(353361/500000)⟩,
   ⟨areaIndex (1,3,5),true,(93349/125000)⟩, ⟨areaIndex (0,5,8),true,(32033/250000)⟩, ⟨areaIndex (1,2,8),true,(102523/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(26631/200000)⟩, ⟨areaIndex (0,5,7),true,(346097/1000000)⟩, ⟨areaIndex (1,3,8),false,(365993/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 34,[19, 16, 496],⟨areaIndex (2,8,9),true,(321943/1000000)⟩⟩, .regular ⟨.polynomial 35,[506, 19, 500],⟨areaIndex (3,5,7),true,(314921/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[504, 24, 501],⟨areaIndex (4,5,7),true,(284269/1000000)⟩⟩, .regular ⟨.polynomial 38,[545, 8, 29, 53, 497],⟨areaIndex (1,2,5),true,(117561/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 520, 531, 9, 32],⟨areaIndex (1,2,3),true,(1732/15625)⟩⟩, .regular ⟨.polynomial 40,[0, 3, 529, 10, 492],⟨areaIndex (2,3,7),true,(1588/15625)⟩⟩,
   .regular ⟨.polynomial 41,[9, 503, 8, 508, 33],⟨areaIndex (0,5,8),true,(128181/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 506, 52, 512, 20],⟨areaIndex (2,5,8),true,(66581/500000)⟩⟩,
   .regular ⟨.polynomial 44,[34, 532, 53, 12, 18, 3, 495],⟨areaIndex (0,2,7),true,(12391/100000)⟩⟩, .regular ⟨.polynomial 7,[10, 533, 6, 4, 523, 15, 497],⟨areaIndex (2,5,7),true,(171051/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 526, 508, 44, 40, 4, 462],⟨areaIndex (4,7,9),true,(97657/1000000)⟩⟩, .regular ⟨.polynomial 55,[516, 11, 508, 45, 42, 51, 35],⟨areaIndex (3,8,9),true,(163247/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(163247/1000000)⟩, ⟨areaIndex (4,7,9),true,(97657/1000000)⟩, ⟨areaIndex (2,5,7),true,(171051/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(12391/100000)⟩, ⟨areaIndex (2,5,8),true,(66581/500000)⟩, ⟨areaIndex (0,5,8),true,(128181/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1588/15625)⟩, ⟨areaIndex (1,2,3),true,(1732/15625)⟩, ⟨areaIndex (1,2,5),true,(117561/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(284269/1000000)⟩, ⟨areaIndex (3,5,7),true,(314921/1000000)⟩, ⟨areaIndex (2,8,9),true,(321943/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 46,[7, 9, 18, 526, 8, 50, 464],⟨areaIndex (1,4,7),true,(32251/250000)⟩⟩, .regular ⟨.polynomial 14,[17, 515, 19, 546, 552, 521, 505],⟨areaIndex (1,4,8),true,(122797/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[51, 516, 19, 547, 40, 522, 506],⟨areaIndex (2,4,8),true,(70753/500000)⟩⟩, .regular ⟨.polynomial 48,[46, 548, 17, 523, 550, 517, 507],⟨areaIndex (4,8,9),true,(61279/500000)⟩⟩,
   .regular ⟨.polynomial 56,[50, 514, 530, 47, 10, 46, 44],⟨areaIndex (3,4,7),true,(27351/200000)⟩⟩, .regular ⟨.polynomial 49,[550, 10, 519],⟨areaIndex (0,4,5),true,(314181/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[542, 5, 1],⟨areaIndex (1,3,4),true,(358759/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 533, 2],⟨areaIndex (2,3,4),true,(331387/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 12, 522],⟨areaIndex (2,4,5),true,(91917/250000)⟩⟩, .regular ⟨.polynomial 20,[11, 37, 519],⟨areaIndex (2,5,9),true,(193061/500000)⟩⟩,
   .regular ⟨.polynomial 21,[527, 10, 519],⟨areaIndex (3,5,9),true,(349247/1000000)⟩⟩, .regular ⟨.polynomial 51,[525, 7, 520],⟨areaIndex (4,5,9),true,(154279/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(154279/500000)⟩, ⟨areaIndex (3,5,9),true,(349247/1000000)⟩, ⟨areaIndex (2,5,9),true,(193061/500000)⟩,
   ⟨areaIndex (2,4,5),true,(91917/250000)⟩, ⟨areaIndex (2,3,4),true,(331387/1000000)⟩, ⟨areaIndex (1,3,4),true,(358759/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(314181/1000000)⟩, ⟨areaIndex (3,4,7),true,(27351/200000)⟩, ⟨areaIndex (4,8,9),true,(61279/500000)⟩,
   ⟨areaIndex (2,4,8),true,(70753/500000)⟩, ⟨areaIndex (1,4,8),true,(122797/1000000)⟩, ⟨areaIndex (1,4,7),true,(32251/250000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(158083/250000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(345721/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(306939/500000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (0,2,5),true,(314181/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8],⟨areaIndex (2,4,5),false,(668613/1000000)⟩⟩, .regular ⟨.polynomial 52,[8],⟨areaIndex (2,3,4),false,(158083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[524, 24, 566, 21, 563, 15, 538],⟨areaIndex (4,7,8),true,(3931/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[522, 533, 24, 564, 35, 12, 37],⟨areaIndex (1,3,8),true,(382873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[523, 534, 25, 565, 23, 546, 22],⟨areaIndex (2,7,8),true,(21379/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[524, 535, 26, 566, 569, 16, 31],⟨areaIndex (3,7,8),true,(12899/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[45, 0, 48, 558, 561, 550, 33],⟨areaIndex (2,7,9),true,(122087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 18, 549, 29, 43, 3, 21],⟨areaIndex (1,7,8),true,(147013/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(147013/1000000)⟩, ⟨areaIndex (2,7,9),true,(122087/1000000)⟩, ⟨areaIndex (3,7,8),true,(12899/100000)⟩,
   ⟨areaIndex (2,7,8),true,(21379/200000)⟩, ⟨areaIndex (1,3,8),true,(382873/1000000)⟩, ⟨areaIndex (4,7,8),true,(3931/40000)⟩,
   ⟨areaIndex (2,3,4),false,(158083/250000)⟩, ⟨areaIndex (2,4,5),false,(668613/1000000)⟩, ⟨areaIndex (0,2,5),true,(314181/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(306939/500000)⟩, ⟨areaIndex (2,5,9),false,(345721/500000)⟩, ⟨areaIndex (2,4,9),false,(158083/250000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 19, 550, 30, 488, 546],⟨areaIndex (3,5,7),false,(306439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[12, 26, 2, 551, 9, 19, 39],⟨areaIndex (0,5,7),true,(34623/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 537, 4, 543, 43, 28],⟨areaIndex (2,5,8),true,(26639/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 536, 23, 541, 21, 41],⟨areaIndex (0,5,8),true,(128207/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 539],⟨areaIndex (1,3,5),true,(746863/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 540],⟨areaIndex (2,3,5),true,(141349/200000)⟩⟩,
   .regular ⟨.polynomial 30,[575, 2, 544],⟨areaIndex (0,4,5),true,(314207/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 573, 541],⟨areaIndex (0,5,9),true,(53223/100000)⟩⟩,
   .regular ⟨.polynomial 58,[29, 5, 546],⟨areaIndex (2,4,5),true,(367701/1000000)⟩⟩, .regular ⟨.polynomial 32,[559, 10, 34],⟨areaIndex (2,4,9),true,(39093/125000)⟩⟩,
   .regular ⟨.polynomial 35,[551, 12, 545],⟨areaIndex (3,5,7),true,(31499/100000)⟩⟩, .regular ⟨.polynomial 37,[549, 16, 546],⟨areaIndex (4,5,7),true,(11371/40000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(11371/40000)⟩, ⟨areaIndex (3,5,7),true,(31499/100000)⟩, ⟨areaIndex (2,4,9),true,(39093/125000)⟩,
   ⟨areaIndex (2,4,5),true,(367701/1000000)⟩, ⟨areaIndex (0,5,9),true,(53223/100000)⟩, ⟨areaIndex (0,4,5),true,(314207/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(141349/200000)⟩, ⟨areaIndex (1,3,5),true,(746863/1000000)⟩, ⟨areaIndex (0,5,8),true,(128207/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(26639/200000)⟩, ⟨areaIndex (0,5,7),true,(34623/100000)⟩, ⟨areaIndex (3,5,7),false,(306439/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 38,[590, 6, 20, 43, 542],⟨areaIndex (1,2,5),true,(23519/200000)⟩⟩, .regular ⟨.polynomial 39,[0, 565, 576, 7, 23],⟨areaIndex (1,2,3),true,(55437/500000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 3, 574, 8, 537],⟨areaIndex (2,3,7),true,(2033/20000)⟩⟩, .regular ⟨.polynomial 41,[8, 548, 7, 553, 24],⟨areaIndex (0,5,8),true,(128231/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 576, 4, 2, 566, 11, 540],⟨areaIndex (2,5,7),true,(171081/1000000)⟩⟩, .regular ⟨.polynomial 55,[558, 7, 550, 33, 30, 38, 24],⟨areaIndex (3,8,9),true,(163509/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[31, 587, 10, 562, 589, 556, 546],⟨areaIndex (4,8,9),true,(61311/500000)⟩⟩, .regular ⟨.polynomial 56,[35, 553, 569, 32, 4, 31, 29],⟨areaIndex (3,4,7),true,(136907/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[594, 555, 13, 23, 28, 25, 27],⟨areaIndex (0,7,8),true,(1177/8000)⟩⟩, .regular ⟨.polynomial 49,[590, 5, 559],⟨areaIndex (0,4,5),true,(314231/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[1, 588, 554],⟨areaIndex (0,8,9),true,(533/1600)⟩⟩, .regular ⟨.polynomial 50,[8, 573, 3],⟨areaIndex (2,3,4),true,(331557/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(331557/1000000)⟩, ⟨areaIndex (0,8,9),true,(533/1600)⟩, ⟨areaIndex (0,4,5),true,(314231/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1177/8000)⟩, ⟨areaIndex (3,4,7),true,(136907/1000000)⟩, ⟨areaIndex (4,8,9),true,(61311/500000)⟩,
   ⟨areaIndex (3,8,9),true,(163509/1000000)⟩, ⟨areaIndex (2,5,7),true,(171081/1000000)⟩, ⟨areaIndex (0,5,8),true,(128231/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2033/20000)⟩, ⟨areaIndex (1,2,3),true,(55437/500000)⟩, ⟨areaIndex (1,2,5),true,(23519/200000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 20,[7, 25, 558],⟨areaIndex (2,5,9),true,(48271/125000)⟩⟩, .regular ⟨.polynomial 21,[566, 7, 558],⟨areaIndex (3,5,9),true,(349509/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (4,5,9),false,(76729/125000)⟩⟩, .regular ⟨.polynomial 52,[3],⟨areaIndex (2,4,5),false,(668443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[1, 561, 9, 566, 6, 20],⟨areaIndex (0,5,8),true,(32061/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(32061/250000)⟩, ⟨areaIndex (2,4,5),false,(668443/1000000)⟩, ⟨areaIndex (4,5,9),false,(76729/125000)⟩,
   ⟨areaIndex (3,5,9),true,(349509/1000000)⟩, ⟨areaIndex (2,5,9),true,(48271/125000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(314231/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(32061/250000)⟩,
   ⟨areaIndex (0,5,9),true,(53223/100000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(533/1600)⟩,
   ⟨areaIndex (2,4,5),false,(668443/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(31499/100000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(349509/1000000)⟩]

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
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmpmStage1
