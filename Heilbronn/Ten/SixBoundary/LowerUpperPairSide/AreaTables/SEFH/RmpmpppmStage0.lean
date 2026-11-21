module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(834591/1000000)), ((21139/200000),(562241/1000000)), ((219313/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((219313/500000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((96183/500000),(788577/1000000)), ((267689/1000000),(199673/250000)), ((21133/200000),(299051/500000)), ((190259/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(291229/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (4,5,7),false,(645588534447/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(344557305677/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(220939123119/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(479603891/500000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(630205497447/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(898425108993/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(64427232709/500000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422535856427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (645588534447/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (344557305677/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (220939123119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (479603891/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (630205497447/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898425108993/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (64427232709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 2 1 3 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 4 2 5 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 4 5 7 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 5 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 0 7 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 4 3 5 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 4 5 7 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 5 3 7 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 7 2 3 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 7 0 2 4 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 7 0 4 8 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 9 2 3 4 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 8 0 4 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 8 1 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 8 2 3 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 8 9 1 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 8 9 1 3 5 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 8 9 2 3 5 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,5,7,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (3,5,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (3,7,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (4,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,7,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,3,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,2,4) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,8,9) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (4,5,7) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 7 3 4 5 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 5 8 1 3 4 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 7 9 0 3 4 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (2,3,5,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (3,5,7,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,3,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,4,8,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (1,3,4) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 8 0 3 5 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,3,4,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def terms77 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms78 : SignedPoly := [((1),[(1,5,7),(5,7,9)]), ((1023/1000),[(1,5,7)]), ((-1023/1000),[(1,5,9)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation79 : Relation := .six 5 7 1 2 3 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (1,3,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   clause77_holds S hs,
   clause78_holds S hs,
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 58, 53],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 54, 21],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 27, 20],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 31, 20],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 42, 63, 52, 18],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[67, 40, 65, 52, 14],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 45, 53, 46, 9],⟨areaIndex (1,2,3),true,(107511/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 46, 54, 47, 17],⟨areaIndex (2,5,9),true,(53377/500000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 35, 53, 47, 14],⟨areaIndex (1,3,9),true,(9067/62500)⟩⟩, .regular ⟨.polynomial 8,[53, 36, 0, 38, 17],⟨areaIndex (3,7,9),true,(106059/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[64, 30, 63, 32, 21],⟨areaIndex (4,5,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 10,[72, 51, 68, 6, 19],⟨areaIndex (0,2,5),true,(11763/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(11763/125000)⟩, ⟨areaIndex (4,5,8),true,(25703/250000)⟩, ⟨areaIndex (3,7,9),true,(106059/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(9067/62500)⟩, ⟨areaIndex (2,5,9),true,(53377/500000)⟩, ⟨areaIndex (1,2,3),true,(107511/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[73, 39, 69, 54, 20],⟨areaIndex (0,5,9),true,(10149/100000)⟩⟩, .regular ⟨.polynomial 12,[8, 40, 58, 5, 19],⟨areaIndex (1,5,9),true,(75751/500000)⟩⟩,
   .regular ⟨.polynomial 13,[54, 32, 6, 43, 16],⟨areaIndex (2,5,7),true,(14483/125000)⟩⟩, .regular ⟨.polynomial 14,[43, 33, 42, 34, 12],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 36, 69, 40, 14],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 47, 69, 56, 30],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[65, 45, 4, 57, 25],⟨areaIndex (2,5,9),true,(55851/500000)⟩⟩, .regular ⟨.polynomial 18,[46, 35, 9, 3, 15],⟨areaIndex (5,7,9),true,(1913/15625)⟩⟩,
   .regular ⟨.polynomial 19,[65, 14, 47, 82, 11, 8, 35],⟨areaIndex (1,5,9),true,(79951/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 74, 40, 81, 55, 75, 33],⟨areaIndex (2,5,8),true,(33309/250000)⟩⟩,
   .regular ⟨.polynomial 21,[41, 74, 38, 76, 2, 75, 34],⟨areaIndex (5,8,9),true,(26841/200000)⟩⟩, .regular ⟨.polynomial 22,[73, 5, 0, 83, 10, 59, 27],⟨areaIndex (0,8,9),true,(73797/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(73797/500000)⟩, ⟨areaIndex (5,8,9),true,(26841/200000)⟩, ⟨areaIndex (2,5,8),true,(33309/250000)⟩,
   ⟨areaIndex (1,5,9),true,(79951/500000)⟩, ⟨areaIndex (5,7,9),true,(1913/15625)⟩, ⟨areaIndex (2,5,9),true,(55851/500000)⟩,
   ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (5,8,9),true,(58263/500000)⟩,
   ⟨areaIndex (2,5,7),true,(14483/125000)⟩, ⟨areaIndex (1,5,9),true,(75751/500000)⟩, ⟨areaIndex (0,5,9),true,(10149/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[73, 6, 40, 84, 0, 61, 23],⟨areaIndex (0,7,9),true,(4999/40000)⟩⟩, .regular ⟨.polynomial 24,[54, 7, 5, 66, 52, 62, 29],⟨areaIndex (3,7,9),true,(23827/200000)⟩⟩,
   .regular ⟨.polynomial 25,[45, 8, 42, 64, 3, 63, 25],⟨areaIndex (5,7,9),true,(24637/200000)⟩⟩, .regular ⟨.polynomial 26,[53, 8, 43, 67, 1, 5, 23],⟨areaIndex (2,5,7),true,(72283/500000)⟩⟩,
   .regular ⟨.polynomial 27,[55, 65, 9, 59, 67, 51, 34],⟨areaIndex (4,7,9),true,(105167/1000000)⟩⟩, .regular ⟨.polynomial 28,[89, 48, 65, 80, 82, 1, 30],⟨areaIndex (0,2,8),true,(16099/100000)⟩⟩,
   .regular ⟨.polynomial 29,[83, 3, 50, 81, 82, 49, 31],⟨areaIndex (0,8,9),true,(15791/100000)⟩⟩, .regular ⟨.polynomial 30,[72, 4, 62, 12, 68, 58, 31],⟨areaIndex (2,3,7),true,(105929/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[86, 48, 19, 53, 84, 51, 32],⟨areaIndex (0,7,8),true,(48889/500000)⟩⟩, .regular ⟨.polynomial 32,[78, 49, 12, 59, 24, 52, 35],⟨areaIndex (1,7,8),true,(57059/500000)⟩⟩,
   .regular ⟨.polynomial 33,[74, 50, 15, 60, 73, 53, 36],⟨areaIndex (2,7,8),true,(102663/1000000)⟩⟩, .regular ⟨.polynomial 34,[28, 12, 80, 68, 30, 59, 41],⟨areaIndex (1,8,9),true,(14023/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(14023/125000)⟩, ⟨areaIndex (2,7,8),true,(102663/1000000)⟩, ⟨areaIndex (1,7,8),true,(57059/500000)⟩,
   ⟨areaIndex (0,7,8),true,(48889/500000)⟩, ⟨areaIndex (2,3,7),true,(105929/1000000)⟩, ⟨areaIndex (0,8,9),true,(15791/100000)⟩,
   ⟨areaIndex (0,2,8),true,(16099/100000)⟩, ⟨areaIndex (4,7,9),true,(105167/1000000)⟩, ⟨areaIndex (2,5,7),true,(72283/500000)⟩,
   ⟨areaIndex (5,7,9),true,(24637/200000)⟩, ⟨areaIndex (3,7,9),true,(23827/200000)⟩, ⟨areaIndex (0,7,9),true,(4999/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[81, 52, 65, 0, 80, 13, 32],⟨areaIndex (1,5,7),true,(86229/500000)⟩⟩, .regular ⟨.polynomial 36,[77, 53, 66, 70, 5, 14, 33],⟨areaIndex (2,5,7),true,(166699/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[93, 91, 21],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 38,[92, 6, 60],⟨areaIndex (0,4,7),true,(141889/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 5, 66],⟨areaIndex (2,3,8),true,(37699/125000)⟩⟩, .regular ⟨.polynomial 40,[78, 6, 62],⟨areaIndex (2,4,8),true,(288663/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[44, 16, 15],⟨areaIndex (3,5,7),false,(571787/1000000)⟩⟩, .regular ⟨.polynomial 42,[71, 45, 20],⟨areaIndex (3,8,9),false,(293451/500000)⟩⟩,
   .regular ⟨.polynomial 43,[70, 18, 60],⟨areaIndex (3,8,9),true,(61027/200000)⟩⟩, .regular ⟨.polynomial 44,[34, 66, 64],⟨areaIndex (4,5,7),true,(72203/250000)⟩⟩,
   .regular ⟨.polynomial 45,[67, 17, 62],⟨areaIndex (4,8,9),true,(291167/1000000)⟩⟩, .regular ⟨.polynomial 46,[40],⟨areaIndex (1,2,5),true,(107511/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(107511/1000000)⟩, ⟨areaIndex (4,8,9),true,(291167/1000000)⟩, ⟨areaIndex (4,5,7),true,(72203/250000)⟩,
   ⟨areaIndex (3,8,9),true,(61027/200000)⟩, ⟨areaIndex (3,8,9),false,(293451/500000)⟩, ⟨areaIndex (3,5,7),false,(571787/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(288663/1000000)⟩, ⟨areaIndex (2,3,8),true,(37699/125000)⟩, ⟨areaIndex (0,4,7),true,(141889/500000)⟩,
   ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (2,5,7),true,(166699/1000000)⟩, ⟨areaIndex (1,5,7),true,(86229/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[80],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 47,[89],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 48,[88],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[65, 9, 104, 21, 45, 62],⟨areaIndex (0,8,9),false,(489147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[66, 10, 105, 22, 13, 93],⟨areaIndex (3,4,8),true,(26709/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[64, 24, 28, 13, 115, 101, 100],⟨areaIndex (1,2,7),true,(119411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[65, 7, 23, 107, 108, 76],⟨areaIndex (4,5,8),true,(52049/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[63, 84, 18, 99, 102, 94, 36],⟨areaIndex (2,7,9),true,(23689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[60, 10, 18, 93, 5, 6],⟨areaIndex (3,4,7),false,(124069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[61, 11, 19, 94, 96, 87, 84],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[15, 77, 84, 86, 98, 20],⟨areaIndex (2,5,8),true,(13999/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[16, 78, 85, 87, 9, 2],⟨areaIndex (3,4,8),false,(246819/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(246819/1000000)⟩, ⟨areaIndex (2,5,8),true,(13999/100000)⟩, ⟨areaIndex (3,7,9),true,(156401/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(124069/500000)⟩, ⟨areaIndex (2,7,9),true,(23689/250000)⟩, ⟨areaIndex (4,5,8),true,(52049/500000)⟩,
   ⟨areaIndex (1,2,7),true,(119411/1000000)⟩, ⟨areaIndex (3,4,8),true,(26709/250000)⟩, ⟨areaIndex (0,8,9),false,(489147/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[62, 33, 2, 89, 10, 60],⟨areaIndex (4,5,7),false,(300577/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[63, 34, 3, 90, 63],⟨areaIndex (5,7,9),false,(189353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[64, 39, 17, 90, 92, 62],⟨areaIndex (4,8,9),false,(296947/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[19, 79, 5, 89, 103, 4, 44],⟨areaIndex (2,5,7),true,(21151/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[20, 80, 6, 90, 91, 41],⟨areaIndex (5,7,9),true,(72867/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 84, 86, 10, 113, 17, 11],⟨areaIndex (1,2,8),true,(136101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 82, 37, 87, 114, 0, 113],⟨areaIndex (1,2,7),true,(64879/500000)⟩⟩, .regular ⟨.polynomial 49,[34, 32],⟨areaIndex (0,2,4),true,(707291/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[35, 84],⟨areaIndex (0,4,9),true,(174407/250000)⟩⟩, .regular ⟨.polynomial 51,[35, 88],⟨areaIndex (1,3,5),true,(44623/62500)⟩⟩,
   .regular ⟨.polynomial 52,[35, 89],⟨areaIndex (2,3,5),true,(702513/1000000)⟩⟩, .regular ⟨.polynomial 53,[36, 90],⟨areaIndex (2,4,5),true,(702513/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(702513/1000000)⟩, ⟨areaIndex (2,3,5),true,(702513/1000000)⟩, ⟨areaIndex (1,3,5),true,(44623/62500)⟩,
   ⟨areaIndex (0,4,9),true,(174407/250000)⟩, ⟨areaIndex (0,2,4),true,(707291/1000000)⟩, ⟨areaIndex (1,2,7),true,(64879/500000)⟩,
   ⟨areaIndex (1,2,8),true,(136101/1000000)⟩, ⟨areaIndex (5,7,9),true,(72867/500000)⟩, ⟨areaIndex (2,5,7),true,(21151/100000)⟩,
   ⟨areaIndex (4,8,9),false,(296947/500000)⟩, ⟨areaIndex (5,7,9),false,(189353/500000)⟩, ⟨areaIndex (4,5,7),false,(300577/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 54,[127, 125, 19],⟨areaIndex (0,3,4),true,(73209/250000)⟩⟩, .regular ⟨.polynomial 55,[6, 116, 110],⟨areaIndex (1,2,4),true,(157879/500000)⟩⟩,
   .regular ⟨.polynomial 2,[76, 16, 9],⟨areaIndex (3,5,7),false,(127993/250000)⟩⟩, .regular ⟨.polynomial 56,[101, 17, 91],⟨areaIndex (3,8,9),true,(342401/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[21, 97, 95],⟨areaIndex (4,5,7),true,(145049/500000)⟩⟩, .regular ⟨.polynomial 4,[139, 5, 65, 3, 91],⟨areaIndex (1,2,5),true,(21563/200000)⟩⟩,
   .regular ⟨.polynomial 5,[140, 60, 10, 125, 87],⟨areaIndex (0,2,9),true,(47971/500000)⟩⟩, .regular ⟨.polynomial 6,[1, 118, 126, 8, 82],⟨areaIndex (1,2,3),true,(54679/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 107, 10, 119, 31],⟨areaIndex (1,3,9),true,(156883/1000000)⟩⟩, .regular ⟨.polynomial 58,[135, 39, 134, 9, 95],⟨areaIndex (4,5,8),true,(104561/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[143, 11, 139, 4, 90],⟨areaIndex (0,2,5),true,(96361/1000000)⟩⟩, .regular ⟨.polynomial 11,[144, 110, 140, 62, 91],⟨areaIndex (0,5,9),true,(55119/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(55119/500000)⟩, ⟨areaIndex (0,2,5),true,(96361/1000000)⟩, ⟨areaIndex (4,5,8),true,(104561/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(156883/1000000)⟩, ⟨areaIndex (1,2,3),true,(54679/500000)⟩, ⟨areaIndex (0,2,9),true,(47971/500000)⟩,
   ⟨areaIndex (1,2,5),true,(21563/200000)⟩, ⟨areaIndex (4,5,7),true,(145049/500000)⟩, ⟨areaIndex (3,8,9),true,(342401/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(127993/250000)⟩, ⟨areaIndex (1,2,4),true,(157879/500000)⟩, ⟨areaIndex (0,3,4),true,(73209/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[6, 111, 14, 65, 35],⟨areaIndex (1,5,9),true,(21303/125000)⟩⟩, .regular ⟨.polynomial 14,[113, 20, 112, 104, 10],⟨areaIndex (5,8,9),true,(76269/500000)⟩⟩,
   .regular ⟨.polynomial 59,[115, 102, 28, 105, 24],⟨areaIndex (3,7,8),true,(53461/500000)⟩⟩, .regular ⟨.polynomial 60,[10, 103, 58, 106, 25],⟨areaIndex (4,7,8),true,(48533/500000)⟩⟩,
   .regular ⟨.polynomial 61,[143, 46, 141, 47, 28],⟨areaIndex (0,2,8),true,(55601/250000)⟩⟩, .regular ⟨.polynomial 15,[144, 42, 142, 13, 29],⟨areaIndex (0,8,9),true,(59681/250000)⟩⟩,
   .regular ⟨.polynomial 15,[145, 43, 143, 14, 38],⟨areaIndex (3,4,8),true,(60229/500000)⟩⟩, .regular ⟨.polynomial 16,[12, 121, 22, 130, 104],⟨areaIndex (2,4,9),true,(293/3125)⟩⟩,
   .regular ⟨.polynomial 17,[139, 119, 7, 131, 99],⟨areaIndex (2,5,9),true,(57101/500000)⟩⟩, .regular ⟨.polynomial 18,[120, 109, 35, 7, 49],⟨areaIndex (5,7,9),true,(150619/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[126, 38, 121, 131, 124, 30, 94],⟨areaIndex (2,3,7),true,(110079/1000000)⟩⟩, .regular ⟨.polynomial 27,[122, 132, 2, 126, 134, 18, 46],⟨areaIndex (4,7,9),true,(22523/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(22523/200000)⟩, ⟨areaIndex (2,3,7),true,(110079/1000000)⟩, ⟨areaIndex (5,7,9),true,(150619/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(57101/500000)⟩, ⟨areaIndex (2,4,9),true,(293/3125)⟩, ⟨areaIndex (3,4,8),true,(60229/500000)⟩,
   ⟨areaIndex (0,8,9),true,(59681/250000)⟩, ⟨areaIndex (0,2,8),true,(55601/250000)⟩, ⟨areaIndex (4,7,8),true,(48533/500000)⟩,
   ⟨areaIndex (3,7,8),true,(53461/500000)⟩, ⟨areaIndex (5,8,9),true,(76269/500000)⟩, ⟨areaIndex (1,5,9),true,(21303/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[142, 115, 139, 124, 140, 14, 39],⟨areaIndex (1,5,8),true,(17861/100000)⟩⟩, .regular ⟨.polynomial 31,[151, 113, 13, 9, 28, 116, 97],⟨areaIndex (0,7,8),true,(9967/100000)⟩⟩,
   .regular ⟨.polynomial 32,[28, 114, 13, 11, 17, 117, 100],⟨areaIndex (1,7,8),true,(24373/200000)⟩⟩, .regular ⟨.polynomial 33,[28, 115, 6, 12, 138, 118, 101],⟨areaIndex (2,7,8),true,(52937/500000)⟩⟩,
   .regular ⟨.polynomial 64,[27, 116, 153, 42, 155, 4, 40],⟨areaIndex (0,7,9),true,(105851/500000)⟩⟩, .regular ⟨.polynomial 37,[156, 154, 10],⟨areaIndex (0,3,4),true,(153229/500000)⟩⟩,
   .regular ⟨.polynomial 38,[155, 4, 14],⟨areaIndex (0,4,7),true,(36217/125000)⟩⟩, .regular ⟨.polynomial 65,[114, 2, 7],⟨areaIndex (0,4,7),false,(27791/50000)⟩⟩,
   .regular ⟨.polynomial 66,[55, 109, 131],⟨areaIndex (2,5,9),false,(654879/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 5, 18],⟨areaIndex (2,3,8),true,(2583/8000)⟩⟩,
   .regular ⟨.polynomial 40,[143, 6, 18],⟨areaIndex (2,4,8),true,(14797/50000)⟩⟩, .regular ⟨.polynomial 67,[135, 20, 126],⟨areaIndex (3,5,7),true,(146461/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(146461/500000)⟩, ⟨areaIndex (2,4,8),true,(14797/50000)⟩, ⟨areaIndex (2,3,8),true,(2583/8000)⟩,
   ⟨areaIndex (2,5,9),false,(654879/1000000)⟩, ⟨areaIndex (0,4,7),false,(27791/50000)⟩, ⟨areaIndex (0,4,7),true,(36217/125000)⟩,
   ⟨areaIndex (0,3,4),true,(153229/500000)⟩, ⟨areaIndex (0,7,9),true,(105851/500000)⟩, ⟨areaIndex (2,7,8),true,(52937/500000)⟩,
   ⟨areaIndex (1,7,8),true,(24373/200000)⟩, ⟨areaIndex (0,7,8),true,(9967/100000)⟩, ⟨areaIndex (1,5,8),true,(17861/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 41,[110, 50, 14],⟨areaIndex (3,5,7),false,(507087/1000000)⟩⟩, .regular ⟨.polynomial 41,[1, 111, 51],⟨areaIndex (5,7,9),false,(22799/62500)⟩⟩,
   .regular ⟨.polynomial 43,[23, 52, 126],⟨areaIndex (3,8,9),true,(356323/1000000)⟩⟩, .regular ⟨.polynomial 44,[29, 23, 130],⟨areaIndex (4,5,7),true,(294627/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 16, 128],⟨areaIndex (4,8,9),true,(302681/1000000)⟩⟩, .regular ⟨.polynomial 47,[42],⟨areaIndex (3,4,5),false,(297487/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[42],⟨areaIndex (2,3,4),false,(297487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[129, 8, 168, 26, 36, 126],⟨areaIndex (0,8,9),false,(30107/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[130, 9, 169, 27, 170, 44],⟨areaIndex (4,5,8),true,(105329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[128, 21, 16, 14, 179, 43, 164],⟨areaIndex (1,2,7),true,(7329/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[129, 5, 28, 171, 132, 26],⟨areaIndex (2,4,8),false,(134851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[123, 7, 55, 156, 4, 5],⟨areaIndex (3,4,7),false,(113057/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(113057/500000)⟩, ⟨areaIndex (2,4,8),false,(134851/250000)⟩, ⟨areaIndex (1,2,7),true,(7329/50000)⟩,
   ⟨areaIndex (4,5,8),true,(105329/1000000)⟩, ⟨areaIndex (0,8,9),false,(30107/62500)⟩, ⟨areaIndex (2,3,4),false,(297487/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(297487/1000000)⟩, ⟨areaIndex (4,8,9),true,(302681/1000000)⟩, ⟨areaIndex (4,5,7),true,(294627/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(356323/1000000)⟩, ⟨areaIndex (5,7,9),false,(22799/62500)⟩, ⟨areaIndex (3,5,7),false,(507087/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 139, 33, 148, 49, 56],⟨areaIndex (2,5,8),true,(10477/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[12, 140, 34, 149, 7, 1],⟨areaIndex (3,4,8),false,(114919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[13, 141, 35, 150, 149, 28],⟨areaIndex (5,8,9),true,(154903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[125, 0, 12, 151, 125],⟨areaIndex (3,8,9),false,(141551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[126, 1, 13, 152, 126],⟨areaIndex (5,8,9),false,(22799/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 141, 67, 38, 55, 28, 40],⟨areaIndex (1,5,7),true,(261963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 142, 68, 39, 55, 5, 33],⟨areaIndex (2,5,7),true,(225591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[3, 143, 69, 40, 154, 4],⟨areaIndex (5,7,9),true,(156779/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 28],⟨areaIndex (0,2,4),true,(356197/500000)⟩⟩, .regular ⟨.polynomial 50,[31, 145],⟨areaIndex (0,4,9),true,(2186/3125)⟩⟩,
   .regular ⟨.polynomial 51,[31, 149],⟨areaIndex (1,3,5),true,(144343/200000)⟩⟩, .regular ⟨.polynomial 52,[31, 150],⟨areaIndex (2,3,5),true,(176431/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(176431/250000)⟩, ⟨areaIndex (1,3,5),true,(144343/200000)⟩, ⟨areaIndex (0,4,9),true,(2186/3125)⟩,
   ⟨areaIndex (0,2,4),true,(356197/500000)⟩, ⟨areaIndex (5,7,9),true,(156779/1000000)⟩, ⟨areaIndex (2,5,7),true,(225591/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(261963/1000000)⟩, ⟨areaIndex (5,8,9),false,(22799/62500)⟩, ⟨areaIndex (3,8,9),false,(141551/250000)⟩,
   ⟨areaIndex (5,8,9),true,(154903/1000000)⟩, ⟨areaIndex (3,4,8),false,(114919/500000)⟩, ⟨areaIndex (2,5,8),true,(10477/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 53,[32, 151],⟨areaIndex (2,4,5),true,(176431/250000)⟩⟩, .regular ⟨.polynomial 55,[15, 176, 170],⟨areaIndex (1,2,4),true,(16629/50000)⟩⟩,
   .regular ⟨.polynomial 2,[136, 76, 6],⟨areaIndex (3,5,7),false,(500927/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 47, 154],⟨areaIndex (4,5,7),true,(59079/200000)⟩⟩,
   .regular ⟨.polynomial 4,[198, 3, 53, 2, 150],⟨areaIndex (1,2,5),true,(110801/1000000)⟩⟩, .regular ⟨.polynomial 5,[199, 45, 8, 184, 146],⟨areaIndex (0,2,9),true,(24157/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 177, 185, 6, 33],⟨areaIndex (1,2,3),true,(23191/200000)⟩⟩, .regular ⟨.polynomial 7,[0, 166, 8, 178, 90],⟨areaIndex (1,3,9),true,(6509/40000)⟩⟩,
   .regular ⟨.polynomial 58,[194, 33, 193, 7, 154],⟨areaIndex (4,5,8),true,(26417/250000)⟩⟩, .regular ⟨.polynomial 11,[202, 168, 198, 56, 149],⟨areaIndex (0,5,9),true,(113203/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 169, 11, 49, 93],⟨areaIndex (1,5,9),true,(43913/250000)⟩⟩, .regular ⟨.polynomial 14,[171, 15, 170, 162, 8],⟨areaIndex (5,8,9),true,(2468/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(2468/15625)⟩, ⟨areaIndex (1,5,9),true,(43913/250000)⟩, ⟨areaIndex (0,5,9),true,(113203/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(26417/250000)⟩, ⟨areaIndex (1,3,9),true,(6509/40000)⟩, ⟨areaIndex (1,2,3),true,(23191/200000)⟩,
   ⟨areaIndex (0,2,9),true,(24157/250000)⟩, ⟨areaIndex (1,2,5),true,(110801/1000000)⟩, ⟨areaIndex (4,5,7),true,(59079/200000)⟩,
   ⟨areaIndex (3,5,7),false,(500927/1000000)⟩, ⟨areaIndex (1,2,4),true,(16629/50000)⟩, ⟨areaIndex (2,4,5),true,(176431/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 59,[36, 160, 86, 163, 34],⟨areaIndex (3,7,8),true,(14319/125000)⟩⟩, .regular ⟨.polynomial 61,[200, 38, 198, 39, 23],⟨areaIndex (0,2,8),true,(31299/125000)⟩⟩,
   .regular ⟨.polynomial 15,[201, 33, 199, 35, 24],⟨areaIndex (0,8,9),true,(133327/500000)⟩⟩, .regular ⟨.polynomial 15,[202, 34, 200, 36, 31],⟨areaIndex (3,4,8),true,(31807/250000)⟩⟩,
   .regular ⟨.polynomial 68,[7, 164, 35, 167, 23],⟨areaIndex (4,7,8),true,(52053/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 179, 19, 188, 162],⟨areaIndex (2,4,9),true,(5879/62500)⟩⟩,
   .regular ⟨.polynomial 17,[197, 177, 7, 189, 157],⟨areaIndex (2,5,9),true,(28723/250000)⟩⟩, .regular ⟨.polynomial 18,[178, 167, 93, 7, 27],⟨areaIndex (5,7,9),true,(157621/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[171, 22, 168, 206, 0, 205, 48],⟨areaIndex (5,8,9),true,(158977/1000000)⟩⟩, .regular ⟨.polynomial 25,[172, 3, 169, 20, 0, 190, 34],⟨areaIndex (5,7,9),true,(165303/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[181, 191, 3, 185, 193, 18, 105],⟨areaIndex (4,7,9),true,(28307/250000)⟩⟩, .regular ⟨.polynomial 63,[201, 174, 198, 183, 199, 14, 35],⟨areaIndex (1,5,8),true,(196463/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(196463/1000000)⟩, ⟨areaIndex (4,7,9),true,(28307/250000)⟩, ⟨areaIndex (5,7,9),true,(165303/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(158977/1000000)⟩, ⟨areaIndex (5,7,9),true,(157621/1000000)⟩, ⟨areaIndex (2,5,9),true,(28723/250000)⟩,
   ⟨areaIndex (2,4,9),true,(5879/62500)⟩, ⟨areaIndex (4,7,8),true,(52053/500000)⟩, ⟨areaIndex (3,4,8),true,(31807/250000)⟩,
   ⟨areaIndex (0,8,9),true,(133327/500000)⟩, ⟨areaIndex (0,2,8),true,(31299/125000)⟩, ⟨areaIndex (3,7,8),true,(14319/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[197, 2, 187, 5, 193, 183, 156],⟨areaIndex (2,3,7),true,(56091/500000)⟩⟩, .regular ⟨.polynomial 31,[211, 173, 15, 8, 27, 176, 157],⟨areaIndex (0,7,8),true,(50581/500000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 174, 15, 13, 18, 177, 160],⟨areaIndex (1,7,8),true,(503/4000)⟩⟩, .regular ⟨.polynomial 33,[27, 175, 8, 14, 198, 178, 161],⟨areaIndex (2,7,8),true,(107409/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[58, 176, 213, 102, 215, 5, 38],⟨areaIndex (0,7,9),true,(233103/1000000)⟩⟩, .regular ⟨.polynomial 37,[216, 214, 13],⟨areaIndex (0,3,4),true,(78307/250000)⟩⟩,
   .regular ⟨.polynomial 69,[218, 1, 104],⟨areaIndex (0,3,9),true,(60313/125000)⟩⟩, .regular ⟨.polynomial 38,[216, 5, 14],⟨areaIndex (0,4,7),true,(74567/250000)⟩⟩,
   .regular ⟨.polynomial 65,[175, 3, 9],⟨areaIndex (0,4,7),false,(266903/500000)⟩⟩, .regular ⟨.polynomial 70,[218, 176, 18],⟨areaIndex (4,8,9),false,(520483/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 6, 21],⟨areaIndex (2,3,8),true,(334143/1000000)⟩⟩, .regular ⟨.polynomial 40,[204, 7, 18],⟨areaIndex (2,4,8),true,(60903/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(60903/200000)⟩, ⟨areaIndex (2,3,8),true,(334143/1000000)⟩, ⟨areaIndex (4,8,9),false,(520483/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(266903/500000)⟩, ⟨areaIndex (0,4,7),true,(74567/250000)⟩, ⟨areaIndex (0,3,9),true,(60313/125000)⟩,
   ⟨areaIndex (0,3,4),true,(78307/250000)⟩, ⟨areaIndex (0,7,9),true,(233103/1000000)⟩, ⟨areaIndex (2,7,8),true,(107409/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(503/4000)⟩, ⟨areaIndex (0,7,8),true,(50581/500000)⟩, ⟨areaIndex (2,3,7),true,(56091/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 67,[196, 23, 187],⟨areaIndex (3,5,7),true,(37569/125000)⟩⟩, .regular ⟨.polynomial 41,[171, 111, 15],⟨areaIndex (3,5,7),false,(492403/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 172, 112],⟨areaIndex (5,7,9),false,(178577/500000)⟩⟩, .regular ⟨.polynomial 43,[26, 113, 187],⟨areaIndex (3,8,9),true,(363953/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[31, 23, 191],⟨areaIndex (4,5,7),true,(151387/500000)⟩⟩, .regular ⟨.polynomial 45,[24, 18, 189],⟨areaIndex (4,8,9),true,(155167/500000)⟩⟩,
   .regular ⟨.polynomial 46,[35],⟨areaIndex (1,2,5),true,(23191/200000)⟩⟩, .regular ⟨.polynomial 47,[43],⟨areaIndex (3,4,5),false,(73569/250000)⟩⟩,
   .regular ⟨.polynomial 48,[43],⟨areaIndex (2,3,4),false,(73569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[191, 9, 230, 31, 39, 188],⟨areaIndex (0,8,9),false,(236539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[192, 10, 231, 32, 232, 45],⟨areaIndex (4,5,8),true,(26643/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[190, 24, 18, 15, 241, 45, 226],⟨areaIndex (1,2,7),true,(39113/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(39113/250000)⟩, ⟨areaIndex (4,5,8),true,(26643/250000)⟩, ⟨areaIndex (0,8,9),false,(236539/500000)⟩,
   ⟨areaIndex (2,3,4),false,(73569/250000)⟩, ⟨areaIndex (3,4,5),false,(73569/250000)⟩, ⟨areaIndex (1,2,5),true,(23191/200000)⟩,
   ⟨areaIndex (4,8,9),true,(155167/500000)⟩, ⟨areaIndex (4,5,7),true,(151387/500000)⟩, ⟨areaIndex (3,8,9),true,(363953/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(178577/500000)⟩, ⟨areaIndex (3,5,7),false,(492403/1000000)⟩, ⟨areaIndex (3,5,7),true,(37569/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[191, 6, 33, 233, 194, 30],⟨areaIndex (2,4,8),false,(127849/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[189, 12, 55, 225, 189],⟨areaIndex (1,5,7),false,(596619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[190, 13, 56, 226, 228, 214],⟨areaIndex (3,4,7),true,(93421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[187, 10, 56, 220, 6, 7],⟨areaIndex (3,4,7),false,(218973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 203, 39, 212, 52, 57],⟨areaIndex (2,5,8),true,(175897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[15, 204, 40, 213, 9, 1],⟨areaIndex (3,4,8),false,(112237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[16, 205, 41, 214, 213, 32],⟨areaIndex (5,8,9),true,(20287/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[189, 0, 15, 215, 189],⟨areaIndex (3,8,9),false,(558811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[190, 1, 16, 216, 190],⟨areaIndex (5,8,9),false,(178577/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 205, 131, 44, 58, 33, 46],⟨areaIndex (1,5,7),true,(54471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[24, 206, 35, 41, 57, 5, 39],⟨areaIndex (2,5,7),true,(233733/1000000)⟩⟩, .regular ⟨.polynomial 49,[33, 31],⟨areaIndex (0,2,4),true,(715421/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(715421/1000000)⟩, ⟨areaIndex (2,5,7),true,(233733/1000000)⟩, ⟨areaIndex (1,5,7),true,(54471/200000)⟩,
   ⟨areaIndex (5,8,9),false,(178577/500000)⟩, ⟨areaIndex (3,8,9),false,(558811/1000000)⟩, ⟨areaIndex (5,8,9),true,(20287/125000)⟩,
   ⟨areaIndex (3,4,8),false,(112237/500000)⟩, ⟨areaIndex (2,5,8),true,(175897/1000000)⟩, ⟨areaIndex (3,4,7),false,(218973/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(93421/1000000)⟩, ⟨areaIndex (1,5,7),false,(596619/1000000)⟩, ⟨areaIndex (2,4,8),false,(127849/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 50,[34, 208],⟨areaIndex (0,4,9),true,(175253/250000)⟩⟩, .regular ⟨.polynomial 51,[34, 212],⟨areaIndex (1,3,5),true,(907/1250)⟩⟩,
   .regular ⟨.polynomial 52,[34, 213],⟨areaIndex (2,3,5),true,(707259/1000000)⟩⟩, .regular ⟨.polynomial 53,[35, 214],⟨areaIndex (2,4,5),true,(707259/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 239, 233],⟨areaIndex (1,2,4),true,(85613/250000)⟩⟩, .regular ⟨.polynomial 71,[241, 240, 14],⟨areaIndex (1,3,4),true,(279421/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 49, 217],⟨areaIndex (4,5,7),true,(151839/500000)⟩⟩, .regular ⟨.polynomial 5,[261, 49, 7, 246, 208],⟨areaIndex (0,2,9),true,(97027/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 239, 247, 5, 95],⟨areaIndex (1,2,3),true,(23381/200000)⟩⟩, .regular ⟨.polynomial 7,[0, 228, 7, 240, 152],⟨areaIndex (1,3,9),true,(163851/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[256, 34, 255, 6, 216],⟨areaIndex (4,5,8),true,(53367/500000)⟩⟩, .regular ⟨.polynomial 11,[264, 230, 260, 60, 211],⟨areaIndex (0,5,9),true,(28669/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(28669/250000)⟩, ⟨areaIndex (4,5,8),true,(53367/500000)⟩, ⟨areaIndex (1,3,9),true,(163851/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(23381/200000)⟩, ⟨areaIndex (0,2,9),true,(97027/1000000)⟩, ⟨areaIndex (4,5,7),true,(151839/500000)⟩,
   ⟨areaIndex (1,3,4),true,(279421/1000000)⟩, ⟨areaIndex (1,2,4),true,(85613/250000)⟩, ⟨areaIndex (2,4,5),true,(707259/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(707259/1000000)⟩, ⟨areaIndex (1,3,5),true,(907/1250)⟩, ⟨areaIndex (0,4,9),true,(175253/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 12,[29, 231, 10, 53, 155],⟨areaIndex (1,5,9),true,(180637/1000000)⟩⟩, .regular ⟨.polynomial 72,[25, 36, 249, 14, 23],⟨areaIndex (2,3,7),true,(115247/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[250, 7, 249, 37, 24],⟨areaIndex (3,4,7),true,(47093/500000)⟩⟩, .regular ⟨.polynomial 59,[38, 223, 149, 226, 36],⟨areaIndex (3,7,8),true,(59493/500000)⟩⟩,
   .regular ⟨.polynomial 61,[263, 40, 261, 41, 22],⟨areaIndex (0,2,8),true,(264597/1000000)⟩⟩, .regular ⟨.polynomial 15,[264, 35, 262, 37, 23],⟨areaIndex (0,8,9),true,(139679/500000)⟩⟩,
   .regular ⟨.polynomial 15,[265, 36, 263, 38, 32],⟨areaIndex (3,4,8),true,(66277/500000)⟩⟩, .regular ⟨.polynomial 68,[8, 227, 37, 230, 22],⟨areaIndex (4,7,8),true,(108601/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 242, 19, 251, 225],⟨areaIndex (2,4,9),true,(5893/62500)⟩⟩, .regular ⟨.polynomial 17,[260, 240, 8, 252, 220],⟨areaIndex (2,5,9),true,(115551/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 267, 233, 22, 54, 268, 49],⟨areaIndex (2,5,8),true,(7363/40000)⟩⟩, .regular ⟨.polynomial 21,[234, 22, 231, 269, 61, 268, 50],⟨areaIndex (5,8,9),true,(41783/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(41783/250000)⟩, ⟨areaIndex (2,5,8),true,(7363/40000)⟩, ⟨areaIndex (2,5,9),true,(115551/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(5893/62500)⟩, ⟨areaIndex (4,7,8),true,(108601/1000000)⟩, ⟨areaIndex (3,4,8),true,(66277/500000)⟩,
   ⟨areaIndex (0,8,9),true,(139679/500000)⟩, ⟨areaIndex (0,2,8),true,(264597/1000000)⟩, ⟨areaIndex (3,7,8),true,(59493/500000)⟩,
   ⟨areaIndex (3,4,7),true,(47093/500000)⟩, ⟨areaIndex (2,3,7),true,(115247/1000000)⟩, ⟨areaIndex (1,5,9),true,(180637/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[235, 3, 232, 20, 0, 253, 35],⟨areaIndex (5,7,9),true,(176159/1000000)⟩⟩, .regular ⟨.polynomial 27,[244, 254, 3, 10, 256, 18, 168],⟨areaIndex (4,7,9),true,(14287/125000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 237, 261, 246, 262, 15, 34],⟨areaIndex (1,5,8),true,(203501/1000000)⟩⟩, .regular ⟨.polynomial 74,[276, 235, 15, 11, 56, 238, 221],⟨areaIndex (0,7,8),true,(103751/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 236, 15, 12, 18, 239, 222],⟨areaIndex (1,7,8),true,(16001/125000)⟩⟩, .regular ⟨.polynomial 33,[26, 237, 7, 13, 260, 240, 223],⟨areaIndex (2,7,8),true,(54153/500000)⟩⟩,
   .regular ⟨.polynomial 64,[60, 238, 275, 164, 277, 4, 36],⟨areaIndex (0,7,9),true,(241921/1000000)⟩⟩, .regular ⟨.polynomial 37,[278, 276, 12],⟨areaIndex (0,3,4),true,(159277/500000)⟩⟩,
   .regular ⟨.polynomial 69,[280, 1, 166],⟨areaIndex (0,3,9),true,(245661/500000)⟩⟩, .regular ⟨.polynomial 38,[278, 5, 13],⟨areaIndex (0,4,7),true,(38169/125000)⟩⟩,
   .regular ⟨.polynomial 65,[237, 3, 8],⟨areaIndex (0,4,7),false,(6549/12500)⟩⟩, .regular ⟨.polynomial 70,[280, 238, 17],⟨areaIndex (4,8,9),false,(507779/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(507779/1000000)⟩, ⟨areaIndex (0,4,7),false,(6549/12500)⟩, ⟨areaIndex (0,4,7),true,(38169/125000)⟩,
   ⟨areaIndex (0,3,9),true,(245661/500000)⟩, ⟨areaIndex (0,3,4),true,(159277/500000)⟩, ⟨areaIndex (0,7,9),true,(241921/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(54153/500000)⟩, ⟨areaIndex (1,7,8),true,(16001/125000)⟩, ⟨areaIndex (0,7,8),true,(103751/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(203501/1000000)⟩, ⟨areaIndex (4,7,9),true,(14287/125000)⟩, ⟨areaIndex (5,7,9),true,(176159/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 75,[272, 271, 21],⟨areaIndex (1,3,4),true,(140093/500000)⟩⟩, .regular ⟨.polynomial 39,[23, 7, 21],⟨areaIndex (2,3,8),true,(342539/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[267, 8, 18],⟨areaIndex (2,4,8),true,(309907/1000000)⟩⟩, .regular ⟨.polynomial 67,[259, 23, 250],⟨areaIndex (3,5,7),true,(152493/500000)⟩⟩,
   .regular ⟨.polynomial 41,[234, 174, 15],⟨areaIndex (3,5,7),false,(481547/1000000)⟩⟩, .regular ⟨.polynomial 41,[1, 235, 175],⟨areaIndex (5,7,9),false,(4409/12500)⟩⟩,
   .regular ⟨.polynomial 43,[26, 176, 250],⟨areaIndex (3,8,9),true,(368387/1000000)⟩⟩, .regular ⟨.polynomial 44,[32, 23, 254],⟨areaIndex (4,5,7),true,(61667/200000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 18, 252],⟨areaIndex (4,8,9),true,(315897/1000000)⟩⟩, .regular ⟨.polynomial 46,[36],⟨areaIndex (1,2,5),true,(23381/200000)⟩⟩,
   .regular ⟨.polynomial 47,[43],⟨areaIndex (3,4,5),false,(292741/1000000)⟩⟩, .regular ⟨.polynomial 48,[43],⟨areaIndex (2,3,4),false,(292741/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(292741/1000000)⟩, ⟨areaIndex (3,4,5),false,(292741/1000000)⟩, ⟨areaIndex (1,2,5),true,(23381/200000)⟩,
   ⟨areaIndex (4,8,9),true,(315897/1000000)⟩, ⟨areaIndex (4,5,7),true,(61667/200000)⟩, ⟨areaIndex (3,8,9),true,(368387/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(4409/12500)⟩, ⟨areaIndex (3,5,7),false,(481547/1000000)⟩, ⟨areaIndex (3,5,7),true,(152493/500000)⟩,
   ⟨areaIndex (2,4,8),true,(309907/1000000)⟩, ⟨areaIndex (2,3,8),true,(342539/1000000)⟩, ⟨areaIndex (1,3,4),true,(140093/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[254, 9, 293, 31, 40, 251],⟨areaIndex (0,8,9),false,(467653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[255, 10, 294, 32, 295, 45],⟨areaIndex (4,5,8),true,(107303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[253, 24, 19, 16, 304, 45, 289],⟨areaIndex (1,2,7),true,(80783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[254, 6, 33, 296, 257, 30],⟨areaIndex (2,4,8),false,(498647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[252, 12, 54, 288, 252],⟨areaIndex (1,5,7),false,(118437/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[253, 13, 55, 289, 16, 277],⟨areaIndex (3,4,7),true,(19007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[250, 10, 55, 283, 6, 7],⟨areaIndex (3,4,7),false,(215127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[14, 266, 39, 275, 8, 0],⟨areaIndex (3,4,8),false,(6913/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[15, 267, 40, 276, 275, 31],⟨areaIndex (5,8,9),true,(168051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[251, 0, 14, 277, 251],⟨areaIndex (3,8,9),false,(17283/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[252, 1, 15, 278, 252],⟨areaIndex (5,8,9),false,(4409/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 267, 193, 43, 57, 32, 46],⟨areaIndex (1,5,7),true,(278741/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(278741/1000000)⟩, ⟨areaIndex (5,8,9),false,(4409/12500)⟩, ⟨areaIndex (3,8,9),false,(17283/31250)⟩,
   ⟨areaIndex (5,8,9),true,(168051/1000000)⟩, ⟨areaIndex (3,4,8),false,(6913/31250)⟩, ⟨areaIndex (3,4,7),false,(215127/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(19007/200000)⟩, ⟨areaIndex (1,5,7),false,(118437/200000)⟩, ⟨areaIndex (2,4,8),false,(498647/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(80783/500000)⟩, ⟨areaIndex (4,5,8),true,(107303/1000000)⟩, ⟨areaIndex (0,8,9),false,(467653/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[24, 268, 34, 40, 56, 37, 38],⟨areaIndex (2,5,7),true,(119673/500000)⟩⟩, .regular ⟨.polynomial 49,[33, 31],⟨areaIndex (0,2,4),true,(718907/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 270],⟨areaIndex (0,4,9),true,(703601/1000000)⟩⟩, .regular ⟨.polynomial 51,[34, 274],⟨areaIndex (1,3,5),true,(363929/500000)⟩⟩,
   .regular ⟨.polynomial 52,[34, 275],⟨areaIndex (2,3,5),true,(177039/250000)⟩⟩, .regular ⟨.polynomial 53,[35, 276],⟨areaIndex (2,4,5),true,(177039/250000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 301, 295],⟨areaIndex (1,2,4),true,(173783/500000)⟩⟩, .regular ⟨.polynomial 71,[303, 302, 13],⟨areaIndex (1,3,4),true,(56207/200000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 48, 279],⟨areaIndex (4,5,7),true,(38613/125000)⟩⟩, .regular ⟨.polynomial 5,[323, 48, 7, 308, 270],⟨areaIndex (0,2,9),true,(1523/15625)⟩⟩,
   .regular ⟨.polynomial 6,[24, 301, 309, 5, 157],⟨areaIndex (1,2,3),true,(117167/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 290, 7, 302, 214],⟨areaIndex (1,3,9),true,(164283/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(164283/1000000)⟩, ⟨areaIndex (1,2,3),true,(117167/1000000)⟩, ⟨areaIndex (0,2,9),true,(1523/15625)⟩,
   ⟨areaIndex (4,5,7),true,(38613/125000)⟩, ⟨areaIndex (1,3,4),true,(56207/200000)⟩, ⟨areaIndex (1,2,4),true,(173783/500000)⟩,
   ⟨areaIndex (2,4,5),true,(177039/250000)⟩, ⟨areaIndex (2,3,5),true,(177039/250000)⟩, ⟨areaIndex (1,3,5),true,(363929/500000)⟩,
   ⟨areaIndex (0,4,9),true,(703601/1000000)⟩, ⟨areaIndex (0,2,4),true,(718907/1000000)⟩, ⟨areaIndex (2,5,7),true,(119673/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 76,[272, 17, 308, 296, 32],⟨areaIndex (1,3,4),false,(26803/40000)⟩⟩, .regular ⟨.polynomial 58,[319, 34, 318, 7, 279],⟨areaIndex (4,5,8),true,(53699/500000)⟩⟩,
   .regular ⟨.polynomial 11,[327, 293, 323, 61, 274],⟨areaIndex (0,5,9),true,(1451/12500)⟩⟩, .regular ⟨.polynomial 12,[29, 294, 11, 53, 218],⟨areaIndex (1,5,9),true,(182179/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[25, 36, 312, 15, 23],⟨areaIndex (2,3,7),true,(120797/1000000)⟩⟩, .regular ⟨.polynomial 73,[313, 8, 312, 37, 24],⟨areaIndex (3,4,7),true,(12051/125000)⟩⟩,
   .regular ⟨.polynomial 59,[38, 286, 212, 289, 36],⟨areaIndex (3,7,8),true,(121651/1000000)⟩⟩, .regular ⟨.polynomial 61,[326, 40, 324, 41, 23],⟨areaIndex (0,2,8),true,(27429/100000)⟩⟩,
   .regular ⟨.polynomial 15,[327, 35, 325, 37, 24],⟨areaIndex (0,8,9),true,(11507/40000)⟩⟩, .regular ⟨.polynomial 15,[328, 36, 326, 38, 32],⟨areaIndex (3,4,8),true,(1701/12500)⟩⟩,
   .regular ⟨.polynomial 68,[8, 290, 37, 293, 23],⟨areaIndex (4,7,8),true,(13951/125000)⟩⟩, .regular ⟨.polynomial 16,[13, 305, 20, 314, 288],⟨areaIndex (2,4,9),true,(47323/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(47323/500000)⟩, ⟨areaIndex (4,7,8),true,(13951/125000)⟩, ⟨areaIndex (3,4,8),true,(1701/12500)⟩,
   ⟨areaIndex (0,8,9),true,(11507/40000)⟩, ⟨areaIndex (0,2,8),true,(27429/100000)⟩, ⟨areaIndex (3,7,8),true,(121651/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12051/125000)⟩, ⟨areaIndex (2,3,7),true,(120797/1000000)⟩, ⟨areaIndex (1,5,9),true,(182179/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(1451/12500)⟩, ⟨areaIndex (4,5,8),true,(53699/500000)⟩, ⟨areaIndex (1,3,4),false,(26803/40000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[323, 303, 8, 315, 283],⟨areaIndex (2,5,9),true,(23151/200000)⟩⟩, .regular ⟨.polynomial 20,[24, 330, 296, 23, 55, 331, 50],⟨areaIndex (2,5,8),true,(94661/500000)⟩⟩,
   .regular ⟨.polynomial 21,[297, 23, 294, 332, 61, 331, 51],⟨areaIndex (5,8,9),true,(2698/15625)⟩⟩, .regular ⟨.polynomial 25,[298, 3, 295, 21, 0, 316, 35],⟨areaIndex (5,7,9),true,(18193/100000)⟩⟩,
   .regular ⟨.polynomial 27,[307, 317, 3, 10, 319, 19, 231],⟨areaIndex (4,7,9),true,(115137/1000000)⟩⟩, .regular ⟨.polynomial 63,[21, 300, 324, 309, 325, 15, 34],⟨areaIndex (1,5,8),true,(52031/250000)⟩⟩,
   .regular ⟨.polynomial 74,[339, 298, 15, 11, 57, 301, 284],⟨areaIndex (0,7,8),true,(105343/1000000)⟩⟩, .regular ⟨.polynomial 32,[27, 299, 15, 12, 19, 302, 285],⟨areaIndex (1,7,8),true,(129137/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 300, 7, 13, 323, 303, 286],⟨areaIndex (2,7,8),true,(108817/1000000)⟩⟩, .regular ⟨.polynomial 64,[61, 301, 338, 227, 340, 4, 37],⟨areaIndex (0,7,9),true,(62019/250000)⟩⟩,
   .regular ⟨.polynomial 37,[341, 339, 12],⟨areaIndex (0,3,4),true,(2013/6250)⟩⟩, .regular ⟨.polynomial 69,[343, 1, 229],⟨areaIndex (0,3,9),true,(497477/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(497477/1000000)⟩, ⟨areaIndex (0,3,4),true,(2013/6250)⟩, ⟨areaIndex (0,7,9),true,(62019/250000)⟩,
   ⟨areaIndex (2,7,8),true,(108817/1000000)⟩, ⟨areaIndex (1,7,8),true,(129137/1000000)⟩, ⟨areaIndex (0,7,8),true,(105343/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(52031/250000)⟩, ⟨areaIndex (4,7,9),true,(115137/1000000)⟩, ⟨areaIndex (5,7,9),true,(18193/100000)⟩,
   ⟨areaIndex (5,8,9),true,(2698/15625)⟩, ⟨areaIndex (2,5,8),true,(94661/500000)⟩, ⟨areaIndex (2,5,9),true,(23151/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 38,[341, 5, 13],⟨areaIndex (0,4,7),true,(309951/1000000)⟩⟩, .regular ⟨.polynomial 65,[300, 3, 8],⟨areaIndex (0,4,7),false,(129231/250000)⟩⟩,
   .regular ⟨.polynomial 70,[343, 301, 17],⟨areaIndex (4,8,9),false,(249731/500000)⟩⟩, .regular ⟨.polynomial 75,[335, 334, 21],⟨areaIndex (1,3,4),true,(35301/125000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 7, 21],⟨areaIndex (2,3,8),true,(70253/200000)⟩⟩, .regular ⟨.polynomial 40,[330, 8, 18],⟨areaIndex (2,4,8),true,(12537/40000)⟩⟩,
   .regular ⟨.polynomial 67,[322, 23, 313],⟨areaIndex (3,5,7),true,(307651/1000000)⟩⟩, .regular ⟨.polynomial 41,[297, 237, 15],⟨areaIndex (3,5,7),false,(7434/15625)⟩⟩,
   .regular ⟨.polynomial 41,[1, 298, 238],⟨areaIndex (5,7,9),false,(70011/200000)⟩⟩, .regular ⟨.polynomial 42,[325, 299, 18],⟨areaIndex (3,8,9),false,(109687/200000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 240, 314],⟨areaIndex (3,8,9),true,(92763/250000)⟩⟩, .regular ⟨.polynomial 44,[33, 24, 318],⟨areaIndex (4,5,7),true,(156003/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(156003/500000)⟩, ⟨areaIndex (3,8,9),true,(92763/250000)⟩, ⟨areaIndex (3,8,9),false,(109687/200000)⟩,
   ⟨areaIndex (5,7,9),false,(70011/200000)⟩, ⟨areaIndex (3,5,7),false,(7434/15625)⟩, ⟨areaIndex (3,5,7),true,(307651/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(12537/40000)⟩, ⟨areaIndex (2,3,8),true,(70253/200000)⟩, ⟨areaIndex (1,3,4),true,(35301/125000)⟩,
   ⟨areaIndex (4,8,9),false,(249731/500000)⟩, ⟨areaIndex (0,4,7),false,(129231/250000)⟩, ⟨areaIndex (0,4,7),true,(309951/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 45,[25, 19, 316],⟨areaIndex (4,8,9),true,(63949/200000)⟩⟩, .support 77 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [42, 36] ⟨areaIndex (1,2,3),true,(59953/500000)⟩,
   .support 78 ⟨areaIndex (1,5,7), areaIndex (5,7,9), areaIndex (1,5,9), (1023/1000)⟩ [50, 5] ⟨areaIndex (1,5,9),true,(573/3125)⟩, .regular ⟨.polynomial 46,[1],⟨areaIndex (1,2,5),true,(59953/500000)⟩⟩,
   .regular ⟨.polynomial 47,[47],⟨areaIndex (3,4,5),false,(72961/250000)⟩⟩, .regular ⟨.polynomial 48,[47],⟨areaIndex (2,3,4),false,(72961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[320, 12, 359, 34, 44, 317],⟨areaIndex (0,8,9),false,(232047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[321, 13, 360, 35, 361, 49],⟨areaIndex (4,5,8),true,(107769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[319, 27, 22, 19, 370, 49, 355],⟨areaIndex (1,2,7),true,(10297/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[320, 8, 36, 362, 323, 33],⟨areaIndex (2,4,8),false,(490279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[318, 15, 58, 354, 318],⟨areaIndex (1,5,7),false,(7369/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[319, 16, 59, 355, 19, 343],⟨areaIndex (3,4,7),true,(603/6250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(603/6250)⟩, ⟨areaIndex (1,5,7),false,(7369/12500)⟩, ⟨areaIndex (2,4,8),false,(490279/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(10297/62500)⟩, ⟨areaIndex (4,5,8),true,(107769/1000000)⟩, ⟨areaIndex (0,8,9),false,(232047/500000)⟩,
   ⟨areaIndex (2,3,4),false,(72961/250000)⟩, ⟨areaIndex (3,4,5),false,(72961/250000)⟩, ⟨areaIndex (1,2,5),true,(59953/500000)⟩,
   ⟨areaIndex (1,5,9),true,(573/3125)⟩, ⟨areaIndex (1,2,3),true,(59953/500000)⟩, ⟨areaIndex (4,8,9),true,(63949/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[316, 12, 59, 349, 6, 7],⟨areaIndex (3,4,7),false,(21261/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[17, 332, 42, 341, 8, 0],⟨areaIndex (3,4,8),false,(21931/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[316, 35, 15, 342, 316],⟨areaIndex (5,8,9),false,(70011/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[17, 331, 257, 44, 59, 33, 12],⟨areaIndex (1,5,7),true,(141377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[25, 332, 35, 41, 58, 38, 39],⟨areaIndex (2,5,7),true,(243019/1000000)⟩⟩, .regular ⟨.polynomial 49,[34, 32],⟨areaIndex (0,2,4),true,(72101/100000)⟩⟩,
   .regular ⟨.polynomial 50,[35, 334],⟨areaIndex (0,4,9),true,(705193/1000000)⟩⟩, .regular ⟨.polynomial 51,[35, 338],⟨areaIndex (1,3,5),true,(728987/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[35, 339],⟨areaIndex (2,3,5),true,(708667/1000000)⟩⟩, .regular ⟨.polynomial 53,[36, 340],⟨areaIndex (2,4,5),true,(708667/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 365, 359],⟨areaIndex (1,2,4),true,(10961/31250)⟩⟩, .regular ⟨.polynomial 71,[367, 366, 11],⟨areaIndex (1,3,4),true,(3531/12500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(3531/12500)⟩, ⟨areaIndex (1,2,4),true,(10961/31250)⟩, ⟨areaIndex (2,4,5),true,(708667/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(708667/1000000)⟩, ⟨areaIndex (1,3,5),true,(728987/1000000)⟩, ⟨areaIndex (0,4,9),true,(705193/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(72101/100000)⟩, ⟨areaIndex (2,5,7),true,(243019/1000000)⟩, ⟨areaIndex (1,5,7),true,(141377/500000)⟩,
   ⟨areaIndex (5,8,9),false,(70011/200000)⟩, ⟨areaIndex (3,4,8),false,(21931/100000)⟩, ⟨areaIndex (3,4,7),false,(21261/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 57,[16, 49, 343],⟨areaIndex (4,5,7),true,(312377/1000000)⟩⟩, .regular ⟨.polynomial 5,[387, 49, 7, 372, 334],⟨areaIndex (0,2,9),true,(97767/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[24, 353, 6, 365, 277],⟨areaIndex (1,3,9),true,(83247/500000)⟩⟩, .regular ⟨.polynomial 76,[335, 14, 371, 359, 32],⟨areaIndex (1,3,4),false,(65617/100000)⟩⟩,
   .regular ⟨.polynomial 58,[382, 34, 381, 6, 342],⟨areaIndex (4,5,8),true,(107823/1000000)⟩⟩, .regular ⟨.polynomial 11,[390, 356, 386, 26, 337],⟨areaIndex (0,5,9),true,(7303/62500)⟩⟩,
   .regular ⟨.polynomial 12,[26, 357, 10, 53, 281],⟨areaIndex (1,5,9),true,(184783/1000000)⟩⟩, .regular ⟨.polynomial 72,[22, 36, 375, 14, 20],⟨areaIndex (2,3,7),true,(31079/250000)⟩⟩,
   .regular ⟨.polynomial 73,[376, 7, 375, 37, 21],⟨areaIndex (3,4,7),true,(24453/250000)⟩⟩, .regular ⟨.polynomial 59,[38, 349, 275, 352, 36],⟨areaIndex (3,7,8),true,(24657/200000)⟩⟩,
   .regular ⟨.polynomial 61,[389, 40, 387, 41, 20],⟨areaIndex (0,2,8),true,(140933/500000)⟩⟩, .regular ⟨.polynomial 15,[390, 34, 388, 36, 21],⟨areaIndex (0,8,9),true,(292937/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(292937/1000000)⟩, ⟨areaIndex (0,2,8),true,(140933/500000)⟩, ⟨areaIndex (3,7,8),true,(24657/200000)⟩,
   ⟨areaIndex (3,4,7),true,(24453/250000)⟩, ⟨areaIndex (2,3,7),true,(31079/250000)⟩, ⟨areaIndex (1,5,9),true,(184783/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(7303/62500)⟩, ⟨areaIndex (4,5,8),true,(107823/1000000)⟩, ⟨areaIndex (1,3,4),false,(65617/100000)⟩,
   ⟨areaIndex (1,3,9),true,(83247/500000)⟩, ⟨areaIndex (0,2,9),true,(97767/1000000)⟩, ⟨areaIndex (4,5,7),true,(312377/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 15,[391, 35, 389, 37, 29],⟨areaIndex (3,4,8),true,(138429/1000000)⟩⟩, .regular ⟨.polynomial 68,[8, 353, 36, 356, 22],⟨areaIndex (4,7,8),true,(113593/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 368, 19, 377, 351],⟨areaIndex (2,4,9),true,(94869/1000000)⟩⟩, .regular ⟨.polynomial 17,[386, 366, 8, 378, 346],⟨areaIndex (2,5,9),true,(116099/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 393, 359, 22, 55, 394, 50],⟨areaIndex (2,5,8),true,(24127/125000)⟩⟩, .regular ⟨.polynomial 21,[360, 22, 357, 395, 61, 394, 51],⟨areaIndex (5,8,9),true,(88167/500000)⟩⟩,
   .regular ⟨.polynomial 25,[361, 3, 358, 20, 0, 379, 32],⟨areaIndex (5,7,9),true,(185869/1000000)⟩⟩, .regular ⟨.polynomial 27,[370, 380, 3, 10, 382, 18, 294],⟨areaIndex (4,7,9),true,(115709/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 363, 387, 372, 388, 15, 31],⟨areaIndex (1,5,8),true,(105703/500000)⟩⟩, .regular ⟨.polynomial 74,[402, 361, 15, 11, 57, 364, 347],⟨areaIndex (0,7,8),true,(26599/250000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 362, 15, 12, 19, 365, 348],⟨areaIndex (1,7,8),true,(65139/500000)⟩⟩, .regular ⟨.polynomial 33,[26, 363, 7, 13, 386, 366, 349],⟨areaIndex (2,7,8),true,(2729/25000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(2729/25000)⟩, ⟨areaIndex (1,7,8),true,(65139/500000)⟩, ⟨areaIndex (0,7,8),true,(26599/250000)⟩,
   ⟨areaIndex (1,5,8),true,(105703/500000)⟩, ⟨areaIndex (4,7,9),true,(115709/1000000)⟩, ⟨areaIndex (5,7,9),true,(185869/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(88167/500000)⟩, ⟨areaIndex (2,5,8),true,(24127/125000)⟩, ⟨areaIndex (2,5,9),true,(116099/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(94869/1000000)⟩, ⟨areaIndex (4,7,8),true,(113593/1000000)⟩, ⟨areaIndex (3,4,8),true,(138429/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 64,[61, 364, 401, 290, 403, 4, 34],⟨areaIndex (0,7,9),true,(25197/100000)⟩⟩, .regular ⟨.polynomial 37,[404, 402, 12],⟨areaIndex (0,3,4),true,(324429/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[406, 1, 292],⟨areaIndex (0,3,9),true,(501371/1000000)⟩⟩, .regular ⟨.polynomial 38,[404, 5, 13],⟨areaIndex (0,4,7),true,(312989/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[363, 3, 8],⟨areaIndex (0,4,7),false,(256229/500000)⟩⟩, .regular ⟨.polynomial 70,[406, 364, 17],⟨areaIndex (4,8,9),false,(2471/5000)⟩⟩,
   .regular ⟨.polynomial 75,[398, 397, 21],⟨areaIndex (1,3,4),true,(70953/250000)⟩⟩, .regular ⟨.polynomial 39,[23, 7, 21],⟨areaIndex (2,3,8),true,(356761/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[393, 8, 18],⟨areaIndex (2,4,8),true,(315753/1000000)⟩⟩, .regular ⟨.polynomial 67,[385, 23, 376],⟨areaIndex (3,5,7),true,(61857/200000)⟩⟩,
   .regular ⟨.polynomial 41,[360, 300, 15],⟨areaIndex (3,5,7),false,(471837/1000000)⟩⟩, .regular ⟨.polynomial 41,[1, 361, 301],⟨areaIndex (5,7,9),false,(348421/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(348421/1000000)⟩, ⟨areaIndex (3,5,7),false,(471837/1000000)⟩, ⟨areaIndex (3,5,7),true,(61857/200000)⟩,
   ⟨areaIndex (2,4,8),true,(315753/1000000)⟩, ⟨areaIndex (2,3,8),true,(356761/1000000)⟩, ⟨areaIndex (1,3,4),true,(70953/250000)⟩,
   ⟨areaIndex (4,8,9),false,(2471/5000)⟩, ⟨areaIndex (0,4,7),false,(256229/500000)⟩, ⟨areaIndex (0,4,7),true,(312989/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(501371/1000000)⟩, ⟨areaIndex (0,3,4),true,(324429/1000000)⟩, ⟨areaIndex (0,7,9),true,(25197/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 42,[388, 362, 18],⟨areaIndex (3,8,9),false,(544773/1000000)⟩⟩, .regular ⟨.polynomial 43,[27, 303, 377],⟨areaIndex (3,8,9),true,(186343/500000)⟩⟩,
   .regular ⟨.polynomial 44,[33, 24, 381],⟨areaIndex (4,5,7),true,(19651/62500)⟩⟩, .regular ⟨.polynomial 45,[25, 19, 379],⟨areaIndex (4,8,9),true,(161151/500000)⟩⟩,
   .support 77 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [41, 36] ⟨areaIndex (1,2,3),true,(125773/1000000)⟩, .support 78 ⟨areaIndex (1,5,7), areaIndex (5,7,9), areaIndex (1,5,9), (1023/1000)⟩ [49, 5] ⟨areaIndex (1,5,9),true,(186451/1000000)⟩,
   .regular ⟨.polynomial 46,[1],⟨areaIndex (1,2,5),true,(125773/1000000)⟩⟩, .regular ⟨.polynomial 47,[46],⟨areaIndex (3,4,5),false,(291333/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[46],⟨areaIndex (2,3,4),false,(291333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[383, 12, 422, 34, 43, 380],⟨areaIndex (0,8,9),false,(230869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[384, 13, 423, 35, 424, 48],⟨areaIndex (4,5,8),true,(27017/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[382, 27, 22, 19, 433, 48, 418],⟨areaIndex (1,2,7),true,(16679/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(16679/100000)⟩, ⟨areaIndex (4,5,8),true,(27017/250000)⟩, ⟨areaIndex (0,8,9),false,(230869/500000)⟩,
   ⟨areaIndex (2,3,4),false,(291333/1000000)⟩, ⟨areaIndex (3,4,5),false,(291333/1000000)⟩, ⟨areaIndex (1,2,5),true,(125773/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(186451/1000000)⟩, ⟨areaIndex (1,2,3),true,(125773/1000000)⟩, ⟨areaIndex (4,8,9),true,(161151/500000)⟩,
   ⟨areaIndex (4,5,7),true,(19651/62500)⟩, ⟨areaIndex (3,8,9),true,(186343/500000)⟩, ⟨areaIndex (3,8,9),false,(544773/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[383, 8, 36, 425, 386, 33],⟨areaIndex (2,4,8),false,(96997/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[381, 15, 57, 417, 381],⟨areaIndex (1,5,7),false,(293943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[378, 11, 57, 411, 5, 6],⟨areaIndex (3,4,7),false,(211023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[16, 394, 41, 403, 7, 0],⟨areaIndex (3,4,8),false,(109041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[378, 34, 14, 404, 378],⟨areaIndex (5,8,9),false,(348421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[16, 393, 319, 43, 57, 32, 11],⟨areaIndex (1,5,7),true,(286233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[24, 394, 34, 40, 56, 37, 38],⟨areaIndex (2,5,7),true,(245619/1000000)⟩⟩, .regular ⟨.polynomial 49,[33, 31],⟨areaIndex (0,2,4),true,(361203/500000)⟩⟩,
   .regular ⟨.polynomial 51,[33, 399],⟨areaIndex (1,3,5),true,(45633/62500)⟩⟩, .regular ⟨.polynomial 52,[33, 400],⟨areaIndex (2,3,5),true,(70901/100000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 401],⟨areaIndex (2,4,5),true,(70901/100000)⟩⟩, .regular ⟨.polynomial 1,[436, 47, 19],⟨areaIndex (0,4,9),true,(708239/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(708239/1000000)⟩, ⟨areaIndex (2,4,5),true,(70901/100000)⟩, ⟨areaIndex (2,3,5),true,(70901/100000)⟩,
   ⟨areaIndex (1,3,5),true,(45633/62500)⟩, ⟨areaIndex (0,2,4),true,(361203/500000)⟩, ⟨areaIndex (2,5,7),true,(245619/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(286233/1000000)⟩, ⟨areaIndex (5,8,9),false,(348421/1000000)⟩, ⟨areaIndex (3,4,8),false,(109041/500000)⟩,
   ⟨areaIndex (3,4,7),false,(211023/1000000)⟩, ⟨areaIndex (1,5,7),false,(293943/500000)⟩, ⟨areaIndex (2,4,8),false,(96997/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 55,[12, 427, 421],⟨areaIndex (1,2,4),true,(35279/100000)⟩⟩, .regular ⟨.polynomial 57,[14, 47, 404],⟨areaIndex (4,5,7),true,(314661/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[448, 47, 6, 433, 395],⟨areaIndex (0,2,9),true,(97961/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 414, 6, 426, 338],⟨areaIndex (1,3,9),true,(1711/10000)⟩⟩,
   .regular ⟨.polynomial 76,[396, 13, 432, 420, 30],⟨areaIndex (1,3,4),false,(323811/500000)⟩⟩, .regular ⟨.polynomial 58,[443, 32, 442, 6, 403],⟨areaIndex (4,5,8),true,(21621/200000)⟩⟩,
   .regular ⟨.polynomial 11,[451, 417, 447, 24, 398],⟨areaIndex (0,5,9),true,(58859/500000)⟩⟩, .regular ⟨.polynomial 12,[24, 418, 10, 51, 342],⟨areaIndex (1,5,9),true,(37939/200000)⟩⟩,
   .regular ⟨.polynomial 72,[20, 34, 436, 13, 18],⟨areaIndex (2,3,7),true,(126603/1000000)⟩⟩, .regular ⟨.polynomial 73,[437, 7, 436, 35, 19],⟨areaIndex (3,4,7),true,(6169/62500)⟩⟩,
   .regular ⟨.polynomial 59,[36, 410, 336, 413, 34],⟨areaIndex (3,7,8),true,(1243/10000)⟩⟩, .regular ⟨.polynomial 61,[450, 38, 448, 39, 19],⟨areaIndex (0,2,8),true,(28679/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(28679/100000)⟩, ⟨areaIndex (3,7,8),true,(1243/10000)⟩, ⟨areaIndex (3,4,7),true,(6169/62500)⟩,
   ⟨areaIndex (2,3,7),true,(126603/1000000)⟩, ⟨areaIndex (1,5,9),true,(37939/200000)⟩, ⟨areaIndex (0,5,9),true,(58859/500000)⟩,
   ⟨areaIndex (4,5,8),true,(21621/200000)⟩, ⟨areaIndex (1,3,4),false,(323811/500000)⟩, ⟨areaIndex (1,3,9),true,(1711/10000)⟩,
   ⟨areaIndex (0,2,9),true,(97961/1000000)⟩, ⟨areaIndex (4,5,7),true,(314661/1000000)⟩, ⟨areaIndex (1,2,4),true,(35279/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 15,[451, 32, 449, 34, 20],⟨areaIndex (0,8,9),true,(148187/500000)⟩⟩, .regular ⟨.polynomial 15,[452, 33, 450, 35, 27],⟨areaIndex (3,4,8),true,(139979/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[8, 414, 34, 417, 21],⟨areaIndex (4,7,8),true,(114883/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 429, 15, 438, 412],⟨areaIndex (2,4,9),true,(23813/250000)⟩⟩,
   .regular ⟨.polynomial 17,[447, 427, 8, 439, 407],⟨areaIndex (2,5,9),true,(116747/1000000)⟩⟩, .regular ⟨.polynomial 20,[22, 454, 420, 21, 53, 455, 48],⟨areaIndex (2,5,8),true,(39097/200000)⟩⟩,
   .regular ⟨.polynomial 21,[421, 18, 418, 456, 59, 455, 49],⟨areaIndex (5,8,9),true,(89569/500000)⟩⟩, .regular ⟨.polynomial 25,[422, 3, 419, 20, 0, 440, 30],⟨areaIndex (5,7,9),true,(7543/40000)⟩⟩,
   .regular ⟨.polynomial 27,[431, 441, 3, 10, 443, 18, 355],⟨areaIndex (4,7,9),true,(3629/31250)⟩⟩, .regular ⟨.polynomial 63,[50, 424, 448, 433, 449, 15, 30],⟨areaIndex (1,5,8),true,(213707/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[463, 422, 15, 11, 55, 425, 408],⟨areaIndex (0,7,8),true,(107119/1000000)⟩⟩, .regular ⟨.polynomial 32,[26, 423, 15, 12, 19, 426, 409],⟨areaIndex (1,7,8),true,(26383/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(26383/200000)⟩, ⟨areaIndex (0,7,8),true,(107119/1000000)⟩, ⟨areaIndex (1,5,8),true,(213707/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(3629/31250)⟩, ⟨areaIndex (5,7,9),true,(7543/40000)⟩, ⟨areaIndex (5,8,9),true,(89569/500000)⟩,
   ⟨areaIndex (2,5,8),true,(39097/200000)⟩, ⟨areaIndex (2,5,9),true,(116747/1000000)⟩, ⟨areaIndex (2,4,9),true,(23813/250000)⟩,
   ⟨areaIndex (4,7,8),true,(114883/1000000)⟩, ⟨areaIndex (3,4,8),true,(139979/1000000)⟩, ⟨areaIndex (0,8,9),true,(148187/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 33,[26, 424, 7, 13, 447, 427, 410],⟨areaIndex (2,7,8),true,(109443/1000000)⟩⟩, .regular ⟨.polynomial 64,[59, 425, 462, 351, 464, 4, 33],⟨areaIndex (0,7,9),true,(254569/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[465, 463, 12],⟨areaIndex (0,3,4),true,(325979/1000000)⟩⟩, .regular ⟨.polynomial 69,[467, 1, 353],⟨areaIndex (0,3,9),true,(50397/100000)⟩⟩,
   .regular ⟨.polynomial 38,[465, 5, 13],⟨areaIndex (0,4,7),true,(157501/500000)⟩⟩, .regular ⟨.polynomial 65,[424, 3, 8],⟨areaIndex (0,4,7),false,(1592/3125)⟩⟩,
   .regular ⟨.polynomial 70,[467, 425, 17],⟨areaIndex (4,8,9),false,(490763/1000000)⟩⟩, .regular ⟨.polynomial 75,[459, 458, 21],⟨areaIndex (1,3,4),true,(8897/31250)⟩⟩,
   .regular ⟨.polynomial 39,[23, 7, 21],⟨areaIndex (2,3,8),true,(180173/500000)⟩⟩, .regular ⟨.polynomial 40,[454, 8, 18],⟨areaIndex (2,4,8),true,(158663/500000)⟩⟩,
   .regular ⟨.polynomial 67,[446, 23, 437],⟨areaIndex (3,5,7),true,(3103/10000)⟩⟩, .regular ⟨.polynomial 41,[421, 361, 15],⟨areaIndex (3,5,7),false,(469131/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(469131/1000000)⟩, ⟨areaIndex (3,5,7),true,(3103/10000)⟩, ⟨areaIndex (2,4,8),true,(158663/500000)⟩,
   ⟨areaIndex (2,3,8),true,(180173/500000)⟩, ⟨areaIndex (1,3,4),true,(8897/31250)⟩, ⟨areaIndex (4,8,9),false,(490763/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(1592/3125)⟩, ⟨areaIndex (0,4,7),true,(157501/500000)⟩, ⟨areaIndex (0,3,9),true,(50397/100000)⟩,
   ⟨areaIndex (0,3,4),true,(325979/1000000)⟩, ⟨areaIndex (0,7,9),true,(254569/1000000)⟩, ⟨areaIndex (2,7,8),true,(109443/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 41,[1, 422, 362],⟨areaIndex (5,7,9),false,(173703/500000)⟩⟩, .regular ⟨.polynomial 42,[449, 423, 18],⟨areaIndex (3,8,9),false,(541969/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 364, 438],⟨areaIndex (3,8,9),true,(373701/1000000)⟩⟩, .regular ⟨.polynomial 44,[33, 24, 442],⟨areaIndex (4,5,7),true,(78997/250000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 19, 440],⟨areaIndex (4,8,9),true,(324011/1000000)⟩⟩, .support 77 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [40, 36] ⟨areaIndex (1,2,3),true,(32363/250000)⟩,
   .regular ⟨.polynomial 46,[0],⟨areaIndex (1,2,5),true,(32363/250000)⟩⟩, .regular ⟨.polynomial 47,[45],⟨areaIndex (3,4,5),false,(29099/100000)⟩⟩,
   .regular ⟨.polynomial 48,[45],⟨areaIndex (2,3,4),false,(29099/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[443, 11, 482, 33, 42, 440],⟨areaIndex (0,8,9),false,(115037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[444, 12, 483, 34, 484, 47],⟨areaIndex (4,5,8),true,(108271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[442, 26, 21, 18, 493, 46, 478],⟨areaIndex (1,2,7),true,(168141/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(168141/1000000)⟩, ⟨areaIndex (4,5,8),true,(108271/1000000)⟩, ⟨areaIndex (0,8,9),false,(115037/250000)⟩,
   ⟨areaIndex (2,3,4),false,(29099/100000)⟩, ⟨areaIndex (3,4,5),false,(29099/100000)⟩, ⟨areaIndex (1,2,5),true,(32363/250000)⟩,
   ⟨areaIndex (1,2,3),true,(32363/250000)⟩, ⟨areaIndex (4,8,9),true,(324011/1000000)⟩, ⟨areaIndex (4,5,7),true,(78997/250000)⟩,
   ⟨areaIndex (3,8,9),true,(373701/1000000)⟩, ⟨areaIndex (3,8,9),false,(541969/1000000)⟩, ⟨areaIndex (5,7,9),false,(173703/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[443, 7, 35, 485, 446, 32],⟨areaIndex (2,4,8),false,(240751/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[441, 14, 55, 477, 441],⟨areaIndex (1,5,7),false,(586871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[438, 10, 55, 471, 5, 6],⟨areaIndex (3,4,7),false,(209917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[15, 454, 40, 463, 7, 0],⟨areaIndex (3,4,8),false,(217233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[438, 33, 13, 464, 438],⟨areaIndex (5,8,9),false,(173703/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[15, 453, 379, 42, 56, 31, 45],⟨areaIndex (1,5,7),true,(3617/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[23, 454, 33, 39, 58, 42, 51],⟨areaIndex (0,2,7),true,(10439/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[24, 455, 34, 40, 56, 37, 38],⟨areaIndex (2,5,7),true,(61903/250000)⟩⟩,
   .regular ⟨.polynomial 49,[33, 31],⟨areaIndex (0,2,4),true,(180853/250000)⟩⟩, .regular ⟨.polynomial 51,[33, 460],⟨areaIndex (1,3,5),true,(146353/200000)⟩⟩,
   .regular ⟨.polynomial 52,[33, 461],⟨areaIndex (2,3,5),true,(709293/1000000)⟩⟩, .regular ⟨.polynomial 53,[34, 462],⟨areaIndex (2,4,5),true,(709293/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(709293/1000000)⟩, ⟨areaIndex (2,3,5),true,(709293/1000000)⟩, ⟨areaIndex (1,3,5),true,(146353/200000)⟩,
   ⟨areaIndex (0,2,4),true,(180853/250000)⟩, ⟨areaIndex (2,5,7),true,(61903/250000)⟩, ⟨areaIndex (0,2,7),true,(10439/40000)⟩,
   ⟨areaIndex (1,5,7),true,(3617/12500)⟩, ⟨areaIndex (5,8,9),false,(173703/500000)⟩, ⟨areaIndex (3,4,8),false,(217233/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(209917/1000000)⟩, ⟨areaIndex (1,5,7),false,(586871/1000000)⟩, ⟨areaIndex (2,4,8),false,(240751/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 1,[497, 47, 19],⟨areaIndex (0,4,9),true,(142677/200000)⟩⟩, .regular ⟨.polynomial 55,[13, 488, 482],⟨areaIndex (1,2,4),true,(354141/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 47, 465],⟨areaIndex (4,5,7),true,(158077/500000)⟩⟩, .regular ⟨.polynomial 5,[509, 47, 6, 494, 456],⟨areaIndex (0,2,9),true,(6133/62500)⟩⟩,
   .regular ⟨.polynomial 7,[22, 475, 6, 487, 399],⟨areaIndex (1,3,9),true,(174083/1000000)⟩⟩, .regular ⟨.polynomial 76,[457, 14, 493, 481, 30],⟨areaIndex (1,3,4),false,(25679/40000)⟩⟩,
   .regular ⟨.polynomial 58,[504, 32, 503, 6, 464],⟨areaIndex (4,5,8),true,(1083/10000)⟩⟩, .regular ⟨.polynomial 10,[512, 8, 508, 24, 459],⟨areaIndex (0,2,5),true,(51547/500000)⟩⟩,
   .regular ⟨.polynomial 11,[513, 479, 509, 60, 460],⟨areaIndex (0,5,9),true,(118633/1000000)⟩⟩, .regular ⟨.polynomial 12,[26, 480, 11, 52, 404],⟨areaIndex (1,5,9),true,(96621/500000)⟩⟩,
   .regular ⟨.polynomial 72,[22, 35, 498, 14, 20],⟨areaIndex (2,3,7),true,(6407/50000)⟩⟩, .regular ⟨.polynomial 73,[499, 8, 498, 36, 21],⟨areaIndex (3,4,7),true,(12409/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(12409/125000)⟩, ⟨areaIndex (2,3,7),true,(6407/50000)⟩, ⟨areaIndex (1,5,9),true,(96621/500000)⟩,
   ⟨areaIndex (0,5,9),true,(118633/1000000)⟩, ⟨areaIndex (0,2,5),true,(51547/500000)⟩, ⟨areaIndex (4,5,8),true,(1083/10000)⟩,
   ⟨areaIndex (1,3,4),false,(25679/40000)⟩, ⟨areaIndex (1,3,9),true,(174083/1000000)⟩, ⟨areaIndex (0,2,9),true,(6133/62500)⟩,
   ⟨areaIndex (4,5,7),true,(158077/500000)⟩, ⟨areaIndex (1,2,4),true,(354141/1000000)⟩, ⟨areaIndex (0,4,9),true,(142677/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 59,[37, 472, 398, 475, 35],⟨areaIndex (3,7,8),true,(24987/200000)⟩⟩, .regular ⟨.polynomial 61,[512, 39, 510, 40, 21],⟨areaIndex (0,2,8),true,(290119/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[513, 33, 511, 35, 22],⟨areaIndex (0,8,9),true,(149349/500000)⟩⟩, .regular ⟨.polynomial 15,[514, 34, 512, 36, 29],⟨areaIndex (3,4,8),true,(141013/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 476, 35, 479, 23],⟨areaIndex (4,7,8),true,(7233/62500)⟩⟩, .regular ⟨.polynomial 16,[13, 491, 16, 500, 474],⟨areaIndex (2,4,9),true,(2397/25000)⟩⟩,
   .regular ⟨.polynomial 17,[509, 489, 8, 501, 469],⟨areaIndex (2,5,9),true,(3663/31250)⟩⟩, .regular ⟨.polynomial 20,[23, 516, 482, 22, 54, 517, 49],⟨areaIndex (2,5,8),true,(98621/500000)⟩⟩,
   .regular ⟨.polynomial 21,[483, 19, 480, 518, 60, 517, 50],⟨areaIndex (5,8,9),true,(181633/1000000)⟩⟩, .regular ⟨.polynomial 25,[484, 3, 481, 21, 0, 502, 32],⟨areaIndex (5,7,9),true,(190597/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[493, 503, 3, 10, 505, 19, 417],⟨areaIndex (4,7,9),true,(58203/500000)⟩⟩, .regular ⟨.polynomial 63,[51, 486, 510, 495, 511, 16, 32],⟨areaIndex (1,5,8),true,(43063/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(43063/200000)⟩, ⟨areaIndex (4,7,9),true,(58203/500000)⟩, ⟨areaIndex (5,7,9),true,(190597/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(181633/1000000)⟩, ⟨areaIndex (2,5,8),true,(98621/500000)⟩, ⟨areaIndex (2,5,9),true,(3663/31250)⟩,
   ⟨areaIndex (2,4,9),true,(2397/25000)⟩, ⟨areaIndex (4,7,8),true,(7233/62500)⟩, ⟨areaIndex (3,4,8),true,(141013/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(149349/500000)⟩, ⟨areaIndex (0,2,8),true,(290119/1000000)⟩, ⟨areaIndex (3,7,8),true,(24987/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 74,[525, 484, 15, 11, 56, 487, 470],⟨areaIndex (0,7,8),true,(1682/15625)⟩⟩, .regular ⟨.polynomial 32,[27, 485, 15, 12, 20, 488, 471],⟨areaIndex (1,7,8),true,(26627/200000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 486, 7, 13, 509, 489, 472],⟨areaIndex (2,7,8),true,(54819/500000)⟩⟩, .regular ⟨.polynomial 64,[60, 487, 524, 413, 526, 4, 35],⟨areaIndex (0,7,9),true,(256347/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[527, 525, 12],⟨areaIndex (0,3,4),true,(327013/1000000)⟩⟩, .regular ⟨.polynomial 69,[529, 1, 415],⟨areaIndex (0,3,9),true,(126437/250000)⟩⟩,
   .regular ⟨.polynomial 38,[527, 5, 13],⟨areaIndex (0,4,7),true,(39547/125000)⟩⟩, .regular ⟨.polynomial 65,[486, 3, 8],⟨areaIndex (0,4,7),false,(63423/125000)⟩⟩,
   .regular ⟨.polynomial 70,[529, 487, 17],⟨areaIndex (4,8,9),false,(488439/1000000)⟩⟩, .regular ⟨.polynomial 75,[521, 520, 21],⟨areaIndex (1,3,4),true,(35659/125000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 7, 21],⟨areaIndex (2,3,8),true,(362713/1000000)⟩⟩, .regular ⟨.polynomial 40,[516, 8, 18],⟨areaIndex (2,4,8),true,(159183/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(159183/500000)⟩, ⟨areaIndex (2,3,8),true,(362713/1000000)⟩, ⟨areaIndex (1,3,4),true,(35659/125000)⟩,
   ⟨areaIndex (4,8,9),false,(488439/1000000)⟩, ⟨areaIndex (0,4,7),false,(63423/125000)⟩, ⟨areaIndex (0,4,7),true,(39547/125000)⟩,
   ⟨areaIndex (0,3,9),true,(126437/250000)⟩, ⟨areaIndex (0,3,4),true,(327013/1000000)⟩, ⟨areaIndex (0,7,9),true,(256347/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(54819/500000)⟩, ⟨areaIndex (1,7,8),true,(26627/200000)⟩, ⟨areaIndex (0,7,8),true,(1682/15625)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 67,[508, 23, 499],⟨areaIndex (3,5,7),true,(62187/200000)⟩⟩, .regular ⟨.polynomial 41,[483, 423, 15],⟨areaIndex (3,5,7),false,(467109/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 484, 424],⟨areaIndex (5,7,9),false,(346771/1000000)⟩⟩, .regular ⟨.polynomial 42,[511, 485, 18],⟨areaIndex (3,8,9),false,(269737/500000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 426, 500],⟨areaIndex (3,8,9),true,(5849/15625)⟩⟩, .regular ⟨.polynomial 44,[34, 24, 504],⟨areaIndex (4,5,7),true,(79257/250000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 19, 502],⟨areaIndex (4,8,9),true,(162567/500000)⟩⟩, .support 77 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [41, 37] ⟨areaIndex (1,2,3),true,(65951/500000)⟩,
   .regular ⟨.polynomial 46,[0],⟨areaIndex (1,2,5),true,(65951/500000)⟩⟩, .regular ⟨.polynomial 47,[46],⟨areaIndex (3,4,5),false,(290707/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[46],⟨areaIndex (2,3,4),false,(290707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[505, 528, 16, 52, 39, 495],⟨areaIndex (2,5,7),false,(230663/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(230663/500000)⟩, ⟨areaIndex (2,3,4),false,(290707/1000000)⟩, ⟨areaIndex (3,4,5),false,(290707/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(65951/500000)⟩, ⟨areaIndex (1,2,3),true,(65951/500000)⟩, ⟨areaIndex (4,8,9),true,(162567/500000)⟩,
   ⟨areaIndex (4,5,7),true,(79257/250000)⟩, ⟨areaIndex (3,8,9),true,(5849/15625)⟩, ⟨areaIndex (3,8,9),false,(269737/500000)⟩,
   ⟨areaIndex (5,7,9),false,(346771/1000000)⟩, ⟨areaIndex (3,5,7),false,(467109/1000000)⟩, ⟨areaIndex (3,5,7),true,(62187/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[506, 12, 545, 34, 44, 503],⟨areaIndex (0,8,9),false,(114773/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[507, 13, 546, 35, 547, 49],⟨areaIndex (4,5,8),true,(10841/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[505, 27, 22, 19, 556, 48, 541],⟨areaIndex (1,2,7),true,(169059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[506, 8, 36, 548, 509, 33],⟨areaIndex (2,4,8),false,(479107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[504, 15, 58, 540, 504],⟨areaIndex (1,5,7),false,(146559/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[501, 11, 57, 534, 6, 7],⟨areaIndex (3,4,7),false,(41811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[16, 517, 41, 526, 8, 0],⟨areaIndex (3,4,8),false,(54143/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[501, 34, 14, 527, 501],⟨areaIndex (5,8,9),false,(346771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[16, 516, 442, 43, 58, 32, 46],⟨areaIndex (1,5,7),true,(292477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[24, 517, 34, 40, 60, 43, 53],⟨areaIndex (0,2,7),true,(262939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[25, 518, 35, 41, 58, 38, 39],⟨areaIndex (2,5,7),true,(12451/50000)⟩⟩, .regular ⟨.polynomial 49,[34, 32],⟨areaIndex (0,2,4),true,(90517/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(90517/125000)⟩, ⟨areaIndex (2,5,7),true,(12451/50000)⟩, ⟨areaIndex (0,2,7),true,(262939/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(292477/1000000)⟩, ⟨areaIndex (5,8,9),false,(346771/1000000)⟩, ⟨areaIndex (3,4,8),false,(54143/250000)⟩,
   ⟨areaIndex (3,4,7),false,(41811/200000)⟩, ⟨areaIndex (1,5,7),false,(146559/250000)⟩, ⟨areaIndex (2,4,8),false,(479107/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(169059/1000000)⟩, ⟨areaIndex (4,5,8),true,(10841/100000)⟩, ⟨areaIndex (0,8,9),false,(114773/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 51,[34, 523],⟨areaIndex (1,3,5),true,(146597/200000)⟩⟩, .regular ⟨.polynomial 52,[34, 524],⟨areaIndex (2,3,5),true,(44343/62500)⟩⟩,
   .regular ⟨.polynomial 53,[35, 525],⟨areaIndex (2,4,5),true,(44343/62500)⟩⟩, .regular ⟨.polynomial 1,[560, 48, 20],⟨areaIndex (0,4,9),true,(22401/31250)⟩⟩,
   .regular ⟨.polynomial 55,[13, 551, 545],⟨areaIndex (1,2,4),true,(355059/1000000)⟩⟩, .regular ⟨.polynomial 57,[15, 48, 528],⟨areaIndex (4,5,7),true,(158569/500000)⟩⟩,
   .regular ⟨.polynomial 5,[572, 48, 6, 557, 519],⟨areaIndex (0,2,9),true,(9829/100000)⟩⟩, .regular ⟨.polynomial 76,[519, 13, 555, 543, 30],⟨areaIndex (1,3,4),false,(637919/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[566, 32, 565, 5, 526],⟨areaIndex (4,5,8),true,(108431/1000000)⟩⟩, .regular ⟨.polynomial 10,[574, 7, 570, 24, 521],⟨areaIndex (0,2,5),true,(103803/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[575, 541, 571, 60, 522],⟨areaIndex (0,5,9),true,(7477/62500)⟩⟩, .regular ⟨.polynomial 12,[26, 542, 10, 52, 466],⟨areaIndex (1,5,9),true,(195653/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(195653/1000000)⟩, ⟨areaIndex (0,5,9),true,(7477/62500)⟩, ⟨areaIndex (0,2,5),true,(103803/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(108431/1000000)⟩, ⟨areaIndex (1,3,4),false,(637919/1000000)⟩, ⟨areaIndex (0,2,9),true,(9829/100000)⟩,
   ⟨areaIndex (4,5,7),true,(158569/500000)⟩, ⟨areaIndex (1,2,4),true,(355059/1000000)⟩, ⟨areaIndex (0,4,9),true,(22401/31250)⟩,
   ⟨areaIndex (2,4,5),true,(44343/62500)⟩, ⟨areaIndex (2,3,5),true,(44343/62500)⟩, ⟨areaIndex (1,3,5),true,(146597/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 72,[21, 35, 560, 13, 19],⟨areaIndex (2,3,7),true,(129171/1000000)⟩⟩, .regular ⟨.polynomial 73,[561, 7, 560, 36, 20],⟨areaIndex (3,4,7),true,(24909/250000)⟩⟩,
   .regular ⟨.polynomial 59,[37, 534, 460, 537, 35],⟨areaIndex (3,7,8),true,(62667/500000)⟩⟩, .regular ⟨.polynomial 61,[574, 39, 572, 40, 20],⟨areaIndex (0,2,8),true,(292467/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[575, 33, 573, 35, 21],⟨areaIndex (0,8,9),true,(60073/200000)⟩⟩, .regular ⟨.polynomial 15,[576, 34, 574, 36, 28],⟨areaIndex (3,4,8),true,(70847/500000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 538, 35, 541, 22],⟨areaIndex (4,7,8),true,(116277/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 553, 15, 562, 536],⟨areaIndex (2,4,9),true,(48153/500000)⟩⟩,
   .regular ⟨.polynomial 17,[571, 551, 8, 563, 531],⟨areaIndex (2,5,9),true,(23507/200000)⟩⟩, .regular ⟨.polynomial 20,[22, 578, 544, 21, 54, 579, 49],⟨areaIndex (2,5,8),true,(49617/250000)⟩⟩,
   .regular ⟨.polynomial 21,[545, 18, 542, 580, 60, 579, 50],⟨areaIndex (5,8,9),true,(183371/1000000)⟩⟩, .regular ⟨.polynomial 25,[546, 3, 543, 20, 0, 564, 31],⟨areaIndex (5,7,9),true,(192007/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(192007/1000000)⟩, ⟨areaIndex (5,8,9),true,(183371/1000000)⟩, ⟨areaIndex (2,5,8),true,(49617/250000)⟩,
   ⟨areaIndex (2,5,9),true,(23507/200000)⟩, ⟨areaIndex (2,4,9),true,(48153/500000)⟩, ⟨areaIndex (4,7,8),true,(116277/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(70847/500000)⟩, ⟨areaIndex (0,8,9),true,(60073/200000)⟩, ⟨areaIndex (0,2,8),true,(292467/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(62667/500000)⟩, ⟨areaIndex (3,4,7),true,(24909/250000)⟩, ⟨areaIndex (2,3,7),true,(129171/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 27,[555, 565, 3, 10, 567, 18, 479],⟨areaIndex (4,7,9),true,(116589/1000000)⟩⟩, .regular ⟨.polynomial 79,[41, 1, 568, 28, 576, 48, 37],⟨areaIndex (1,3,9),true,(88271/500000)⟩⟩,
   .regular ⟨.polynomial 63,[52, 549, 573, 558, 574, 17, 32],⟨areaIndex (1,5,8),true,(108257/500000)⟩⟩, .regular ⟨.polynomial 74,[588, 547, 16, 12, 57, 550, 533],⟨areaIndex (0,7,8),true,(108063/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 548, 16, 13, 2, 551, 534],⟨areaIndex (1,7,8),true,(134021/1000000)⟩⟩, .regular ⟨.polynomial 33,[27, 549, 8, 14, 572, 552, 535],⟨areaIndex (2,7,8),true,(109767/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[61, 550, 587, 476, 589, 5, 35],⟨areaIndex (0,7,9),true,(64413/250000)⟩⟩, .regular ⟨.polynomial 37,[590, 588, 13],⟨areaIndex (0,3,4),true,(163847/500000)⟩⟩,
   .regular ⟨.polynomial 38,[589, 4, 13],⟨areaIndex (0,4,7),true,(15867/50000)⟩⟩, .regular ⟨.polynomial 65,[548, 2, 8],⟨areaIndex (0,4,7),false,(63237/125000)⟩⟩,
   .regular ⟨.polynomial 70,[591, 549, 17],⟨areaIndex (4,8,9),false,(121693/250000)⟩⟩, .regular ⟨.polynomial 75,[583, 582, 21],⟨areaIndex (1,3,4),true,(71409/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(71409/250000)⟩, ⟨areaIndex (4,8,9),false,(121693/250000)⟩, ⟨areaIndex (0,4,7),false,(63237/125000)⟩,
   ⟨areaIndex (0,4,7),true,(15867/50000)⟩, ⟨areaIndex (0,3,4),true,(163847/500000)⟩, ⟨areaIndex (0,7,9),true,(64413/250000)⟩,
   ⟨areaIndex (2,7,8),true,(109767/1000000)⟩, ⟨areaIndex (1,7,8),true,(134021/1000000)⟩, ⟨areaIndex (0,7,8),true,(108063/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(108257/500000)⟩, ⟨areaIndex (1,3,9),true,(88271/500000)⟩, ⟨areaIndex (4,7,9),true,(116589/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 39,[23, 6, 21],⟨areaIndex (2,3,8),true,(22767/62500)⟩⟩, .regular ⟨.polynomial 40,[578, 7, 18],⟨areaIndex (2,4,8),true,(79761/250000)⟩⟩,
   .regular ⟨.polynomial 67,[570, 23, 561],⟨areaIndex (3,5,7),true,(155667/500000)⟩⟩, .regular ⟨.polynomial 41,[545, 485, 15],⟨areaIndex (3,5,7),false,(465699/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 546, 486],⟨areaIndex (5,7,9),false,(86593/250000)⟩⟩, .regular ⟨.polynomial 42,[573, 547, 18],⟨areaIndex (3,8,9),false,(67217/125000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 488, 562],⟨areaIndex (3,8,9),true,(74947/200000)⟩⟩, .regular ⟨.polynomial 44,[34, 24, 566],⟨areaIndex (4,5,7),true,(79427/250000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 19, 564],⟨areaIndex (4,8,9),true,(162933/500000)⟩⟩, .support 77 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [40, 37] ⟨areaIndex (1,2,3),true,(33413/250000)⟩,
   .regular ⟨.polynomial 46,[0],⟨areaIndex (1,2,5),true,(33413/250000)⟩⟩, .regular ⟨.polynomial 47,[45],⟨areaIndex (3,4,5),false,(18157/62500)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(18157/62500)⟩, ⟨areaIndex (1,2,5),true,(33413/250000)⟩, ⟨areaIndex (1,2,3),true,(33413/250000)⟩,
   ⟨areaIndex (4,8,9),true,(162933/500000)⟩, ⟨areaIndex (4,5,7),true,(79427/250000)⟩, ⟨areaIndex (3,8,9),true,(74947/200000)⟩,
   ⟨areaIndex (3,8,9),false,(67217/125000)⟩, ⟨areaIndex (5,7,9),false,(86593/250000)⟩, ⟨areaIndex (3,5,7),false,(465699/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(155667/500000)⟩, ⟨areaIndex (2,4,8),true,(79761/250000)⟩, ⟨areaIndex (2,3,8),true,(22767/62500)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 48,[45],⟨areaIndex (2,3,4),false,(18157/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[567, 590, 16, 51, 39, 557],⟨areaIndex (2,5,7),false,(460287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[568, 12, 607, 34, 43, 565],⟨areaIndex (0,8,9),false,(229199/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[569, 13, 608, 35, 609, 48],⟨areaIndex (4,5,8),true,(54251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[567, 27, 21, 19, 618, 47, 603],⟨areaIndex (1,2,7),true,(33943/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[568, 8, 36, 610, 571, 33],⟨areaIndex (2,4,8),false,(477393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[566, 15, 57, 602, 566],⟨areaIndex (1,5,7),false,(585837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[563, 11, 56, 596, 6, 7],⟨areaIndex (3,4,7),false,(208451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[16, 579, 41, 588, 8, 0],⟨areaIndex (3,4,8),false,(21611/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[563, 34, 14, 589, 563],⟨areaIndex (5,8,9),false,(86593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[16, 578, 504, 43, 57, 31, 46],⟨areaIndex (1,5,7),true,(5893/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[24, 579, 34, 40, 56, 37, 38],⟨areaIndex (2,5,7),true,(125007/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(125007/500000)⟩, ⟨areaIndex (1,5,7),true,(5893/20000)⟩, ⟨areaIndex (5,8,9),false,(86593/250000)⟩,
   ⟨areaIndex (3,4,8),false,(21611/100000)⟩, ⟨areaIndex (3,4,7),false,(208451/1000000)⟩, ⟨areaIndex (1,5,7),false,(585837/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(477393/1000000)⟩, ⟨areaIndex (1,2,7),true,(33943/200000)⟩, ⟨areaIndex (4,5,8),true,(54251/500000)⟩,
   ⟨areaIndex (0,8,9),false,(229199/500000)⟩, ⟨areaIndex (2,5,7),false,(460287/1000000)⟩, ⟨areaIndex (2,3,4),false,(18157/62500)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 49,[32, 30],⟨areaIndex (0,2,4),true,(18117/25000)⟩⟩, .regular ⟨.polynomial 51,[32, 584],⟨areaIndex (1,3,5),true,(733871/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[32, 585],⟨areaIndex (2,3,5),true,(709617/1000000)⟩⟩, .regular ⟨.polynomial 53,[33, 586],⟨areaIndex (2,4,5),true,(709617/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[621, 47, 19],⟨areaIndex (0,4,9),true,(719231/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 612, 606],⟨areaIndex (1,2,4),true,(71143/200000)⟩⟩,
   .regular ⟨.polynomial 57,[14, 47, 589],⟨areaIndex (4,5,7),true,(317779/1000000)⟩⟩, .regular ⟨.polynomial 5,[633, 47, 6, 618, 580],⟨areaIndex (0,2,9),true,(49203/500000)⟩⟩,
   .regular ⟨.polynomial 58,[626, 30, 625, 4, 586],⟨areaIndex (4,5,8),true,(27129/250000)⟩⟩, .regular ⟨.polynomial 12,[22, 600, 7, 48, 524],⟨areaIndex (1,5,9),true,(49341/250000)⟩⟩,
   .regular ⟨.polynomial 73,[618, 3, 617, 31, 15],⟨areaIndex (3,4,7),true,(99869/1000000)⟩⟩, .regular ⟨.polynomial 59,[32, 591, 517, 594, 30],⟨areaIndex (3,7,8),true,(25117/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(25117/200000)⟩, ⟨areaIndex (3,4,7),true,(99869/1000000)⟩, ⟨areaIndex (1,5,9),true,(49341/250000)⟩,
   ⟨areaIndex (4,5,8),true,(27129/250000)⟩, ⟨areaIndex (0,2,9),true,(49203/500000)⟩, ⟨areaIndex (4,5,7),true,(317779/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(71143/200000)⟩, ⟨areaIndex (0,4,9),true,(719231/1000000)⟩, ⟨areaIndex (2,4,5),true,(709617/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(709617/1000000)⟩, ⟨areaIndex (1,3,5),true,(733871/1000000)⟩, ⟨areaIndex (0,2,4),true,(18117/25000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 61,[631, 34, 629, 35, 15],⟨areaIndex (0,2,8),true,(58811/200000)⟩⟩, .regular ⟨.polynomial 15,[632, 28, 630, 30, 16],⟨areaIndex (0,8,9),true,(150747/500000)⟩⟩,
   .regular ⟨.polynomial 15,[633, 29, 631, 31, 23],⟨areaIndex (3,4,8),true,(71069/500000)⟩⟩, .regular ⟨.polynomial 68,[6, 595, 30, 598, 17],⟨areaIndex (4,7,8),true,(11663/100000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 610, 11, 619, 593],⟨areaIndex (2,4,9),true,(96603/1000000)⟩⟩, .regular ⟨.polynomial 17,[628, 608, 7, 620, 588],⟨areaIndex (2,5,9),true,(117761/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 635, 601, 17, 48, 636, 44],⟨areaIndex (2,5,8),true,(99679/500000)⟩⟩, .regular ⟨.polynomial 21,[602, 14, 599, 637, 55, 636, 45],⟨areaIndex (5,8,9),true,(184611/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[603, 3, 600, 16, 0, 621, 26],⟨areaIndex (5,7,9),true,(193021/1000000)⟩⟩, .regular ⟨.polynomial 27,[612, 622, 3, 10, 624, 14, 536],⟨areaIndex (4,7,9),true,(11671/100000)⟩⟩,
   .regular ⟨.polynomial 79,[36, 1, 625, 23, 633, 43, 32],⟨areaIndex (1,3,9),true,(44621/250000)⟩⟩, .regular ⟨.polynomial 63,[47, 606, 630, 615, 631, 14, 27],⟨areaIndex (1,5,8),true,(217341/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(217341/1000000)⟩, ⟨areaIndex (1,3,9),true,(44621/250000)⟩, ⟨areaIndex (4,7,9),true,(11671/100000)⟩,
   ⟨areaIndex (5,7,9),true,(193021/1000000)⟩, ⟨areaIndex (5,8,9),true,(184611/1000000)⟩, ⟨areaIndex (2,5,8),true,(99679/500000)⟩,
   ⟨areaIndex (2,5,9),true,(117761/1000000)⟩, ⟨areaIndex (2,4,9),true,(96603/1000000)⟩, ⟨areaIndex (4,7,8),true,(11663/100000)⟩,
   ⟨areaIndex (3,4,8),true,(71069/500000)⟩, ⟨areaIndex (0,8,9),true,(150747/500000)⟩, ⟨areaIndex (0,2,8),true,(58811/200000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 32,[22, 604, 14, 12, 1, 607, 590],⟨areaIndex (1,7,8),true,(33667/250000)⟩⟩, .regular ⟨.polynomial 33,[22, 605, 7, 13, 628, 608, 591],⟨areaIndex (2,7,8),true,(109853/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[54, 606, 643, 532, 645, 4, 29],⟨areaIndex (0,7,9),true,(64637/250000)⟩⟩, .regular ⟨.polynomial 37,[646, 644, 12],⟨areaIndex (0,3,4),true,(164069/500000)⟩⟩,
   .regular ⟨.polynomial 69,[648, 1, 534],⟨areaIndex (0,3,9),true,(507949/1000000)⟩⟩, .regular ⟨.polynomial 70,[646, 604, 15],⟨areaIndex (4,8,9),false,(485643/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[638, 5, 18],⟨areaIndex (1,3,8),true,(353253/1000000)⟩⟩, .regular ⟨.polynomial 40,[632, 5, 15],⟨areaIndex (2,4,8),true,(319483/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[624, 598, 12],⟨areaIndex (3,8,9),false,(33531/62500)⟩⟩, .regular ⟨.polynomial 43,[21, 539, 613],⟨areaIndex (3,8,9),true,(187493/500000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 18, 617],⟨areaIndex (4,5,7),true,(159073/500000)⟩⟩, .regular ⟨.polynomial 48,[31],⟨areaIndex (2,3,4),false,(290383/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(290383/1000000)⟩, ⟨areaIndex (4,5,7),true,(159073/500000)⟩, ⟨areaIndex (3,8,9),true,(187493/500000)⟩,
   ⟨areaIndex (3,8,9),false,(33531/62500)⟩, ⟨areaIndex (2,4,8),true,(319483/1000000)⟩, ⟨areaIndex (1,3,8),true,(353253/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(485643/1000000)⟩, ⟨areaIndex (0,3,9),true,(507949/1000000)⟩, ⟨areaIndex (0,3,4),true,(164069/500000)⟩,
   ⟨areaIndex (0,7,9),true,(64637/250000)⟩, ⟨areaIndex (2,7,8),true,(109853/1000000)⟩, ⟨areaIndex (1,7,8),true,(33667/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[614, 4, 653, 23, 654, 32],⟨areaIndex (4,5,8),true,(54281/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[4, 617, 543, 25, 35, 13, 27],⟨areaIndex (1,5,7),true,(296189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[8, 618, 16, 22, 34, 19, 20],⟨areaIndex (2,5,7),true,(25071/100000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(25071/100000)⟩, ⟨areaIndex (1,5,7),true,(296189/1000000)⟩, ⟨areaIndex (4,5,8),true,(54281/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(164069/500000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(507949/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(64637/250000)⟩, ⟨areaIndex (1,2,4),true,(71143/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(733871/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(353253/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(296189/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(217341/1000000)⟩, ⟨areaIndex (2,3,4),false,(290383/1000000)⟩, ⟨areaIndex (2,5,7),true,(25071/100000)⟩,
   ⟨areaIndex (2,5,8),true,(99679/500000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(187493/500000)⟩,
   ⟨areaIndex (4,5,7),true,(159073/500000)⟩, ⟨areaIndex (4,5,8),true,(54281/500000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(193021/1000000)⟩, ⟨areaIndex (5,8,9),true,(184611/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpppmStage0
