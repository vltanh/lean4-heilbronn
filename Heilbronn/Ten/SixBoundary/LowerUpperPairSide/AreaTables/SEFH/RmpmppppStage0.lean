module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmppppStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (4,5,7),false,(645588534447/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(344557305677/500000000000)⟩, ⟨areaIndex (2,4,9),false,(280687/500000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(479603891/500000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,7),false,(630205497447/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(149064574847/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(103594493947/125000000000)⟩,
   ⟨areaIndex (0,1,3),false,(875302308569/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(4628789/31250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (280687/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (479603891/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (149064574847/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (103594493947/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (875302308569/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (4628789/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 4 2 5 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 4 5 7 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 4 2 3 5 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 4 2 3 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 4 3 5 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 4 5 7 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 7 0 4 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 8 0 1 4 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 9 0 1 2 4

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 9 0 1 4 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 9 0 1 4 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 9 0 2 4 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 5 9 1 3 4 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 8 0 4 5 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 8 1 3 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 8 2 3 5 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 8 9 2 3 5 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,4,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (3,5,7,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (3,7,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (4,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,5,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (4,7,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,1,4) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (3,8,9) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (4,5,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (4,8,9) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 0 4 1 2 5 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 4 1 5 7 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 4 2 5 7 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 5 7 1 2 3 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 7 9 0 3 4 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,4,8,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,4,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,5,7,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (3,5,7,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((-1),[(0,7,9),(0,1,7)]), ((1023/1000),[(0,7,9)]), ((-1023/1000),[(1,7,9)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation76 : Relation := .fan (2,3,5) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (2,3,8) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (2,4,8) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨0,1,4,7,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 0 7 1 2 4 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 0 8 1 3 4 9

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 0 8 1 4 7 9

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 0 8 3 4 7 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 2 7 0 1 8 9

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 4 7 0 1 2 9

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 4 7 1 2 5 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 5 7 0 1 4 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 5 7 0 1 4 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 5 7 1 2 4 9

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 8 9 0 1 4 7

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (0,2,4,8)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (0,3,5,8)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (0,4,7,9)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (1,3,4,7)

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (1,4,5,7)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .fan (0,2,4) 7

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .fan (0,4,7) 8

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 53, 41],⟨areaIndex (0,1,8),false,(114189/250000)⟩⟩, .regular ⟨.polynomial 0,[18, 62, 54],⟨areaIndex (1,4,8),false,(160689/250000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 28, 23],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 32, 23],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[68, 56, 67, 62, 20],⟨areaIndex (0,1,9),true,(146423/1000000)⟩⟩, .regular ⟨.polynomial 4,[68, 49, 0, 52, 23],⟨areaIndex (1,4,9),true,(49257/500000)⟩⟩,
   .regular ⟨.polynomial 5,[68, 0, 1, 49, 23],⟨areaIndex (1,5,9),true,(133669/1000000)⟩⟩, .regular ⟨.polynomial 6,[71, 43, 67, 55, 17],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[72, 44, 68, 56, 23],⟨areaIndex (1,2,4),true,(491/4000)⟩⟩, .regular ⟨.polynomial 7,[58, 47, 57, 48, 12],⟨areaIndex (1,2,3),true,(10621/100000)⟩⟩,
   .regular ⟨.polynomial 7,[59, 48, 58, 49, 21],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 8,[1, 39, 57, 49, 17],⟨areaIndex (1,3,9),true,(144131/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(144131/1000000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (1,2,3),true,(10621/100000)⟩,
   ⟨areaIndex (1,2,4),true,(491/4000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,5,9),true,(133669/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(49257/500000)⟩, ⟨areaIndex (0,1,9),true,(146423/1000000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (1,4,8),false,(160689/250000)⟩, ⟨areaIndex (0,1,8),false,(114189/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 9,[72, 54, 66, 3, 29],⟨areaIndex (2,4,7),true,(119201/1000000)⟩⟩, .regular ⟨.polynomial 10,[76, 49, 65, 4, 29],⟨areaIndex (1,4,9),true,(169843/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[69, 55, 67, 57, 31],⟨areaIndex (4,5,8),true,(54593/500000)⟩⟩, .regular ⟨.polynomial 12,[69, 1, 67, 57, 32],⟨areaIndex (4,7,9),true,(27011/200000)⟩⟩,
   .regular ⟨.polynomial 13,[78, 44, 73, 9, 25],⟨areaIndex (0,5,9),true,(51423/500000)⟩⟩, .regular ⟨.polynomial 14,[66, 42, 60, 6, 22],⟨areaIndex (1,5,9),true,(78117/500000)⟩⟩,
   .regular ⟨.polynomial 15,[47, 39, 46, 40, 15],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩, .regular ⟨.polynomial 16,[75, 60, 72, 64, 18],⟨areaIndex (3,4,8),true,(56807/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 51, 72, 58, 34],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 18,[69, 49, 3, 59, 29],⟨areaIndex (2,5,9),true,(112327/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[53, 43, 50, 6, 22],⟨areaIndex (3,7,9),true,(60573/500000)⟩⟩, .regular ⟨.polynomial 20,[51, 42, 0, 4, 19],⟨areaIndex (5,7,9),true,(125231/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(125231/1000000)⟩, ⟨areaIndex (3,7,9),true,(60573/500000)⟩, ⟨areaIndex (2,5,9),true,(112327/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (3,4,8),true,(56807/500000)⟩, ⟨areaIndex (5,8,9),true,(58263/500000)⟩,
   ⟨areaIndex (1,5,9),true,(78117/500000)⟩, ⟨areaIndex (0,5,9),true,(51423/500000)⟩, ⟨areaIndex (4,7,9),true,(27011/200000)⟩,
   ⟨areaIndex (4,5,8),true,(54593/500000)⟩, ⟨areaIndex (1,4,9),true,(169843/1000000)⟩, ⟨areaIndex (2,4,7),true,(119201/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[0, 84, 59, 79, 2, 78, 36],⟨areaIndex (2,5,7),true,(7209/50000)⟩⟩, .regular ⟨.polynomial 22,[47, 77, 44, 80, 1, 78, 38],⟨areaIndex (5,8,9),true,(67309/500000)⟩⟩,
   .regular ⟨.polynomial 23,[65, 68, 56, 17, 1, 73, 33],⟨areaIndex (2,3,7),true,(34071/250000)⟩⟩, .regular ⟨.polynomial 24,[55, 18, 5, 74, 65, 70, 33],⟨areaIndex (1,4,9),true,(173443/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[58, 0, 4, 75, 56, 70, 35],⟨areaIndex (3,7,9),true,(18643/125000)⟩⟩, .regular ⟨.polynomial 26,[51, 1, 48, 72, 3, 71, 27],⟨areaIndex (5,7,9),true,(144987/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[83, 0, 53, 81, 82, 52, 31],⟨areaIndex (0,8,9),true,(161051/1000000)⟩⟩, .regular ⟨.polynomial 28,[94, 5, 3, 81, 26, 16, 43],⟨areaIndex (1,5,8),true,(142639/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[96, 57, 23, 15, 95, 10, 48],⟨areaIndex (1,5,9),true,(87979/500000)⟩⟩, .regular ⟨.polynomial 30,[96, 3, 75, 16, 87, 0, 33],⟨areaIndex (0,1,7),true,(94239/500000)⟩⟩,
   .regular ⟨.polynomial 31,[97, 8, 75, 17, 87, 1, 34],⟨areaIndex (0,1,8),true,(163871/1000000)⟩⟩, .regular ⟨.polynomial 32,[95, 5, 22, 18, 89, 13, 35],⟨areaIndex (0,2,7),true,(170659/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(170659/1000000)⟩, ⟨areaIndex (0,1,8),true,(163871/1000000)⟩, ⟨areaIndex (0,1,7),true,(94239/500000)⟩,
   ⟨areaIndex (1,5,9),true,(87979/500000)⟩, ⟨areaIndex (1,5,8),true,(142639/1000000)⟩, ⟨areaIndex (0,8,9),true,(161051/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(144987/1000000)⟩, ⟨areaIndex (3,7,9),true,(18643/125000)⟩, ⟨areaIndex (1,4,9),true,(173443/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(34071/250000)⟩, ⟨areaIndex (5,8,9),true,(67309/500000)⟩, ⟨areaIndex (2,5,7),true,(7209/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[83, 6, 68, 3, 78, 64, 36],⟨areaIndex (1,3,7),true,(121151/1000000)⟩⟩, .regular ⟨.polynomial 34,[92, 56, 20, 61, 89, 59, 37],⟨areaIndex (0,7,8),true,(97927/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[84, 57, 5, 65, 26, 60, 40],⟨areaIndex (1,7,8),true,(23169/200000)⟩⟩, .regular ⟨.polynomial 36,[78, 58, 17, 66, 77, 61, 41],⟨areaIndex (2,7,8),true,(20547/200000)⟩⟩,
   .regular ⟨.polynomial 37,[79, 59, 70, 74, 13, 14, 36],⟨areaIndex (2,5,7),true,(6931/40000)⟩⟩, .regular ⟨.polynomial 38,[97, 94, 21],⟨areaIndex (0,3,4),true,(149807/500000)⟩⟩,
   .regular ⟨.polynomial 39,[95, 4, 66],⟨areaIndex (0,4,7),true,(283927/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 4, 70],⟨areaIndex (1,3,8),true,(82499/250000)⟩⟩,
   .regular ⟨.polynomial 41,[86, 5, 68],⟨areaIndex (1,4,8),true,(60369/200000)⟩⟩, .regular ⟨.polynomial 42,[47, 16, 15],⟨areaIndex (3,5,7),false,(64997/125000)⟩⟩,
   .regular ⟨.polynomial 43,[73, 17, 65],⟨areaIndex (3,8,9),true,(41893/125000)⟩⟩, .regular ⟨.polynomial 44,[32, 71, 69],⟨areaIndex (4,5,7),true,(147593/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(147593/500000)⟩, ⟨areaIndex (3,8,9),true,(41893/125000)⟩, ⟨areaIndex (3,5,7),false,(64997/125000)⟩,
   ⟨areaIndex (1,4,8),true,(60369/200000)⟩, ⟨areaIndex (1,3,8),true,(82499/250000)⟩, ⟨areaIndex (0,4,7),true,(283927/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(149807/500000)⟩, ⟨areaIndex (2,5,7),true,(6931/40000)⟩, ⟨areaIndex (2,7,8),true,(20547/200000)⟩,
   ⟨areaIndex (1,7,8),true,(23169/200000)⟩, ⟨areaIndex (0,7,8),true,(97927/1000000)⟩, ⟨areaIndex (1,3,7),true,(121151/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[48, 32, 18],⟨areaIndex (4,5,7),false,(56503/100000)⟩⟩, .regular ⟨.polynomial 46,[73, 33, 68],⟨areaIndex (4,8,9),true,(64211/200000)⟩⟩,
   .regular ⟨.polynomial 47,[40],⟨areaIndex (1,2,5),true,(10621/100000)⟩⟩, .regular ⟨.polynomial 48,[84],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 48,[91],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 49,[90],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,1, true⟩,[71, 96, 11, 20, 71],⟨areaIndex (0,1,7),false,(451829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[72, 97, 12, 21, 115, 46],⟨areaIndex (2,4,7),true,(119931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[73, 98, 13, 22, 115, 5, 61],⟨areaIndex (2,5,7),false,(108451/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,4,9, true⟩,[74, 99, 14, 23, 109, 29],⟨areaIndex (4,7,9),true,(68649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[75, 13, 111, 23, 53, 70],⟨areaIndex (0,8,9),false,(222191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[76, 14, 112, 24, 17, 106],⟨areaIndex (3,4,8),true,(25149/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(25149/200000)⟩, ⟨areaIndex (0,8,9),false,(222191/500000)⟩, ⟨areaIndex (4,7,9),true,(68649/500000)⟩,
   ⟨areaIndex (2,5,7),false,(108451/250000)⟩, ⟨areaIndex (2,4,7),true,(119931/1000000)⟩, ⟨areaIndex (0,1,7),false,(451829/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(10621/100000)⟩, ⟨areaIndex (4,8,9),true,(64211/200000)⟩, ⟨areaIndex (4,5,7),false,(56503/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[77, 15, 113, 25, 115, 103],⟨areaIndex (4,5,8),true,(447/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[77, 5, 18, 25, 76, 65],⟨areaIndex (2,7,9),false,(397471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[74, 12, 31, 115, 78, 41],⟨areaIndex (2,4,8),false,(617269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[68, 15, 22, 7, 127, 126, 125],⟨areaIndex (0,1,7),true,(211127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[69, 16, 23, 8, 10, 11],⟨areaIndex (3,4,7),false,(7683/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[70, 17, 24, 9, 103, 96, 93],⟨areaIndex (3,7,9),true,(4369/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 90, 26, 10, 15, 109, 34],⟨areaIndex (1,5,7),true,(52779/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[21, 89, 94, 96, 113, 0],⟨areaIndex (1,5,8),true,(161883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[22, 90, 95, 97, 107, 27],⟨areaIndex (2,5,8),true,(31023/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[23, 91, 96, 98, 16, 4],⟨areaIndex (3,4,8),false,(120257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[24, 92, 97, 99, 98, 40],⟨areaIndex (5,8,9),true,(18757/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[73, 41, 5, 101, 73],⟨areaIndex (5,7,9),false,(360347/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(360347/1000000)⟩, ⟨areaIndex (5,8,9),true,(18757/125000)⟩, ⟨areaIndex (3,4,8),false,(120257/500000)⟩,
   ⟨areaIndex (2,5,8),true,(31023/200000)⟩, ⟨areaIndex (1,5,8),true,(161883/1000000)⟩, ⟨areaIndex (1,5,7),true,(52779/250000)⟩,
   ⟨areaIndex (3,7,9),true,(4369/25000)⟩, ⟨areaIndex (3,4,7),false,(7683/31250)⟩, ⟨areaIndex (0,1,7),true,(211127/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(617269/1000000)⟩, ⟨areaIndex (2,7,9),false,(397471/1000000)⟩, ⟨areaIndex (4,5,8),true,(447/4000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[74, 1, 25, 101, 74],⟨areaIndex (3,8,9),false,(571051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[75, 2, 26, 102, 104, 73],⟨areaIndex (4,8,9),false,(57563/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 93, 8, 101, 120, 6, 41],⟨areaIndex (1,5,7),true,(125417/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 94, 9, 102, 114, 6, 53],⟨areaIndex (2,5,7),true,(220151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[3, 95, 10, 103, 104, 5],⟨areaIndex (5,7,9),true,(31789/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[28, 99, 101, 16, 140, 139, 13],⟨areaIndex (0,1,8),true,(215283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[29, 100, 102, 17, 121, 3],⟨areaIndex (1,5,8),true,(40959/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,1, false⟩,[5, 98, 21, 103, 142, 1, 74],⟨areaIndex (0,1,7),true,(50263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,5, true⟩,[6, 99, 22, 104, 123, 1, 47],⟨areaIndex (1,5,7),true,(31431/125000)⟩⟩, .regular ⟨.polynomial 50,[43, 42],⟨areaIndex (0,1,4),true,(360311/500000)⟩⟩,
   .regular ⟨.polynomial 51,[44, 42],⟨areaIndex (0,2,4),true,(88439/125000)⟩⟩, .regular ⟨.polynomial 52,[45, 102],⟨areaIndex (0,4,9),true,(697777/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(697777/1000000)⟩, ⟨areaIndex (0,2,4),true,(88439/125000)⟩, ⟨areaIndex (0,1,4),true,(360311/500000)⟩,
   ⟨areaIndex (1,5,7),true,(31431/125000)⟩, ⟨areaIndex (0,1,7),true,(50263/200000)⟩, ⟨areaIndex (1,5,8),true,(40959/250000)⟩,
   ⟨areaIndex (0,1,8),true,(215283/1000000)⟩, ⟨areaIndex (5,7,9),true,(31789/200000)⟩, ⟨areaIndex (2,5,7),true,(220151/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(125417/500000)⟩, ⟨areaIndex (4,8,9),false,(57563/100000)⟩, ⟨areaIndex (3,8,9),false,(571051/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[45, 106],⟨areaIndex (1,3,5),true,(143139/200000)⟩⟩, .regular ⟨.polynomial 54,[46, 107],⟨areaIndex (1,4,5),true,(143139/200000)⟩⟩,
   .regular ⟨.polynomial 55,[46, 108],⟨areaIndex (2,3,5),true,(140517/200000)⟩⟩, .regular ⟨.polynomial 56,[47, 109],⟨areaIndex (2,4,5),true,(140517/200000)⟩⟩,
   .regular ⟨.polynomial 57,[105, 8, 130],⟨areaIndex (0,4,7),false,(484441/1000000)⟩⟩, .regular ⟨.polynomial 0,[106, 11, 142],⟨areaIndex (1,4,8),false,(520473/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[146, 143, 30],⟨areaIndex (0,3,4),true,(62349/200000)⟩⟩, .regular ⟨.polynomial 1,[93, 25, 14],⟨areaIndex (3,5,7),false,(240201/500000)⟩⟩,
   .regular ⟨.polynomial 59,[119, 26, 111],⟨areaIndex (3,8,9),true,(9019/25000)⟩⟩, .regular ⟨.polynomial 60,[32, 117, 115],⟨areaIndex (4,5,7),true,(1191/4000)⟩⟩,
   .regular ⟨.polynomial 61,[118, 36, 113],⟨areaIndex (4,8,9),true,(161649/500000)⟩⟩, .regular ⟨.polynomial 3,[159, 11, 13, 87, 111],⟨areaIndex (0,1,9),true,(150719/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(150719/1000000)⟩, ⟨areaIndex (4,8,9),true,(161649/500000)⟩, ⟨areaIndex (4,5,7),true,(1191/4000)⟩,
   ⟨areaIndex (3,8,9),true,(9019/25000)⟩, ⟨areaIndex (3,5,7),false,(240201/500000)⟩, ⟨areaIndex (0,3,4),true,(62349/200000)⟩,
   ⟨areaIndex (1,4,8),false,(520473/1000000)⟩, ⟨areaIndex (0,4,7),false,(484441/1000000)⟩, ⟨areaIndex (2,4,5),true,(140517/200000)⟩,
   ⟨areaIndex (2,3,5),true,(140517/200000)⟩, ⟨areaIndex (1,4,5),true,(143139/200000)⟩, ⟨areaIndex (1,3,5),true,(143139/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 6,[160, 75, 13, 144, 106],⟨areaIndex (0,2,9),true,(95969/1000000)⟩⟩, .regular ⟨.polynomial 6,[161, 76, 14, 145, 112],⟨areaIndex (1,2,4),true,(124879/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 136, 146, 11, 101],⟨areaIndex (1,2,3),true,(109151/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 141, 56, 1, 116],⟨areaIndex (2,4,7),true,(122177/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 79, 16, 2, 116],⟨areaIndex (1,4,9),true,(87489/500000)⟩⟩, .regular ⟨.polynomial 11,[156, 56, 154, 15, 118],⟨areaIndex (4,5,8),true,(14273/125000)⟩⟩,
   .regular ⟨.polynomial 12,[59, 1, 18, 144, 119],⟨areaIndex (4,7,9),true,(17281/125000)⟩⟩, .regular ⟨.polynomial 62,[165, 16, 160, 52, 112],⟨areaIndex (0,2,5),true,(19183/200000)⟩⟩,
   .regular ⟨.polynomial 13,[166, 132, 161, 71, 113],⟨areaIndex (0,5,9),true,(57381/500000)⟩⟩, .regular ⟨.polynomial 15,[134, 28, 133, 127, 13],⟨areaIndex (5,8,9),true,(165119/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[136, 125, 40, 128, 34],⟨areaIndex (3,7,8),true,(29277/250000)⟩⟩, .regular ⟨.polynomial 64,[13, 126, 4, 129, 35],⟨areaIndex (4,7,8),true,(28131/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(28131/250000)⟩, ⟨areaIndex (3,7,8),true,(29277/250000)⟩, ⟨areaIndex (5,8,9),true,(165119/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(57381/500000)⟩, ⟨areaIndex (0,2,5),true,(19183/200000)⟩, ⟨areaIndex (4,7,9),true,(17281/125000)⟩,
   ⟨areaIndex (4,5,8),true,(14273/125000)⟩, ⟨areaIndex (1,4,9),true,(87489/500000)⟩, ⟨areaIndex (2,4,7),true,(122177/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(109151/1000000)⟩, ⟨areaIndex (1,2,4),true,(124879/1000000)⟩, ⟨areaIndex (0,2,9),true,(95969/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[164, 63, 161, 64, 38],⟨areaIndex (0,1,8),true,(48863/200000)⟩⟩, .regular ⟨.polynomial 65,[165, 14, 162, 16, 39],⟨areaIndex (0,8,9),true,(52901/200000)⟩⟩,
   .regular ⟨.polynomial 65,[166, 15, 163, 17, 51],⟨areaIndex (3,4,8),true,(143159/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 142, 27, 149, 125],⟨areaIndex (2,4,9),true,(4689/50000)⟩⟩,
   .regular ⟨.polynomial 18,[160, 140, 79, 150, 120],⟨areaIndex (2,5,9),true,(114933/1000000)⟩⟩, .regular ⟨.polynomial 20,[141, 132, 47, 7, 40],⟨areaIndex (5,7,9),true,(81777/500000)⟩⟩,
   .regular ⟨.polynomial 66,[63, 30, 1, 32, 162, 169, 130],⟨areaIndex (1,5,9),true,(93913/500000)⟩⟩, .regular ⟨.polynomial 67,[34, 168, 137, 33, 76, 170, 26],⟨areaIndex (1,5,8),true,(208851/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[40, 169, 138, 33, 76, 171, 27],⟨areaIndex (2,5,8),true,(197809/1000000)⟩⟩, .regular ⟨.polynomial 22,[139, 33, 136, 172, 3, 170, 28],⟨areaIndex (5,8,9),true,(91603/500000)⟩⟩,
   .regular ⟨.polynomial 24,[146, 20, 5, 165, 156, 32, 66],⟨areaIndex (1,4,9),true,(93853/500000)⟩⟩, .regular ⟨.polynomial 26,[141, 0, 138, 33, 1, 161, 29],⟨areaIndex (5,7,9),true,(97079/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(97079/500000)⟩, ⟨areaIndex (1,4,9),true,(93853/500000)⟩, ⟨areaIndex (5,8,9),true,(91603/500000)⟩,
   ⟨areaIndex (2,5,8),true,(197809/1000000)⟩, ⟨areaIndex (1,5,8),true,(208851/1000000)⟩, ⟨areaIndex (1,5,9),true,(93913/500000)⟩,
   ⟨areaIndex (5,7,9),true,(81777/500000)⟩, ⟨areaIndex (2,5,9),true,(114933/1000000)⟩, ⟨areaIndex (2,4,9),true,(4689/50000)⟩,
   ⟨areaIndex (3,4,8),true,(143159/1000000)⟩, ⟨areaIndex (0,8,9),true,(52901/200000)⟩, ⟨areaIndex (0,1,8),true,(48863/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 69,[21, 0, 158, 39, 168, 150, 63],⟨areaIndex (1,3,9),true,(162571/1000000)⟩⟩, .regular ⟨.polynomial 33,[168, 1, 153, 6, 163, 149, 121],⟨areaIndex (1,3,7),true,(32769/250000)⟩⟩,
   .regular ⟨.polynomial 34,[177, 141, 17, 14, 38, 144, 122],⟨areaIndex (0,7,8),true,(20461/200000)⟩⟩, .regular ⟨.polynomial 35,[38, 142, 8, 16, 2, 145, 125],⟨areaIndex (1,7,8),true,(127347/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[37, 143, 11, 17, 162, 146, 126],⟨areaIndex (2,7,8),true,(107417/1000000)⟩⟩, .regular ⟨.polynomial 70,[34, 144, 178, 59, 181, 22, 55],⟨areaIndex (0,7,9),true,(120787/500000)⟩⟩,
   .regular ⟨.polynomial 38,[182, 179, 15],⟨areaIndex (0,3,4),true,(329159/1000000)⟩⟩, .regular ⟨.polynomial 39,[180, 4, 19],⟨areaIndex (0,4,7),true,(307829/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[181, 140, 18],⟨areaIndex (4,8,9),false,(65329/125000)⟩⟩, .regular ⟨.polynomial 40,[7, 5, 22],⟨areaIndex (1,3,8),true,(375531/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[172, 6, 22],⟨areaIndex (1,4,8),true,(332871/1000000)⟩⟩, .regular ⟨.polynomial 72,[31, 6, 23],⟨areaIndex (2,4,8),true,(171059/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(171059/500000)⟩, ⟨areaIndex (1,4,8),true,(332871/1000000)⟩, ⟨areaIndex (1,3,8),true,(375531/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(65329/125000)⟩, ⟨areaIndex (0,4,7),true,(307829/1000000)⟩, ⟨areaIndex (0,3,4),true,(329159/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(120787/500000)⟩, ⟨areaIndex (2,7,8),true,(107417/1000000)⟩, ⟨areaIndex (1,7,8),true,(127347/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(20461/200000)⟩, ⟨areaIndex (1,3,7),true,(32769/250000)⟩, ⟨areaIndex (1,3,9),true,(162571/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 73,[75, 70, 12],⟨areaIndex (2,5,9),false,(637117/1000000)⟩⟩, .regular ⟨.polynomial 74,[162, 26, 155],⟨areaIndex (3,5,7),true,(75777/250000)⟩⟩,
   .regular ⟨.polynomial 42,[136, 68, 14],⟨areaIndex (3,5,7),false,(445189/1000000)⟩⟩, .regular ⟨.polynomial 43,[28, 69, 154],⟨areaIndex (3,8,9),true,(96217/250000)⟩⟩,
   .regular ⟨.polynomial 44,[34, 28, 158],⟨areaIndex (4,5,7),true,(79927/250000)⟩⟩, .regular ⟨.polynomial 45,[137, 34, 17],⟨areaIndex (4,5,7),false,(256333/500000)⟩⟩,
   .regular ⟨.polynomial 46,[30, 35, 157],⟨areaIndex (4,8,9),true,(85943/250000)⟩⟩, .support 75 ⟨areaIndex (0,7,9), areaIndex (0,1,7), areaIndex (1,7,9), (1023/1000)⟩ [13, 84] ⟨areaIndex (1,7,9),true,(134877/1000000)⟩,
   .regular ⟨.polynomial 47,[41],⟨areaIndex (1,2,5),true,(109151/1000000)⟩⟩, .regular ⟨.polynomial 48,[54],⟨areaIndex (3,4,5),false,(59483/200000)⟩⟩,
   .regular ⟨.polynomial 49,[54],⟨areaIndex (2,3,4),false,(59483/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,1, true⟩,[160, 185, 15, 63, 160],⟨areaIndex (0,1,7),false,(427927/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(427927/1000000)⟩, ⟨areaIndex (2,3,4),false,(59483/200000)⟩, ⟨areaIndex (3,4,5),false,(59483/200000)⟩,
   ⟨areaIndex (1,2,5),true,(109151/1000000)⟩, ⟨areaIndex (1,7,9),true,(134877/1000000)⟩, ⟨areaIndex (4,8,9),true,(85943/250000)⟩,
   ⟨areaIndex (4,5,7),false,(256333/500000)⟩, ⟨areaIndex (4,5,7),true,(79927/250000)⟩, ⟨areaIndex (3,8,9),true,(96217/250000)⟩,
   ⟨areaIndex (3,5,7),false,(445189/1000000)⟩, ⟨areaIndex (3,5,7),true,(75777/250000)⟩, ⟨areaIndex (2,5,9),false,(637117/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[161, 186, 16, 64, 208, 160],⟨areaIndex (0,2,7),false,(210329/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[162, 187, 17, 65, 62, 47],⟨areaIndex (2,4,7),true,(62889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[163, 188, 18, 66, 42, 5, 151],⟨areaIndex (2,5,7),false,(50487/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,4,9, true⟩,[164, 189, 19, 67, 63, 28],⟨areaIndex (4,7,9),true,(74011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[165, 17, 201, 39, 165],⟨areaIndex (0,1,8),false,(80577/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[166, 18, 202, 40, 53, 161],⟨areaIndex (0,8,9),false,(8219/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[167, 19, 203, 41, 23, 197],⟨areaIndex (3,4,8),true,(37207/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[168, 20, 204, 42, 206, 65],⟨areaIndex (4,5,8),true,(58833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, true⟩,[164, 13, 42, 205, 169, 33],⟨areaIndex (1,4,8),false,(14759/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[165, 14, 43, 206, 169, 41],⟨areaIndex (2,4,8),false,(256789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[163, 20, 73, 32, 202, 192, 41],⟨areaIndex (2,7,9),true,(95903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[162, 18, 74, 197, 56, 195, 68],⟨areaIndex (2,3,7),true,(87199/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(87199/500000)⟩, ⟨areaIndex (2,7,9),true,(95903/1000000)⟩, ⟨areaIndex (2,4,8),false,(256789/500000)⟩,
   ⟨areaIndex (1,4,8),false,(14759/31250)⟩, ⟨areaIndex (4,5,8),true,(58833/500000)⟩, ⟨areaIndex (3,4,8),true,(37207/250000)⟩,
   ⟨areaIndex (0,8,9),false,(8219/20000)⟩, ⟨areaIndex (0,1,8),false,(80577/200000)⟩, ⟨areaIndex (4,7,9),true,(74011/500000)⟩,
   ⟨areaIndex (2,5,7),false,(50487/125000)⟩, ⟨areaIndex (2,4,7),true,(62889/500000)⟩, ⟨areaIndex (0,2,7),false,(210329/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[163, 19, 75, 198, 35, 187, 184],⟨areaIndex (3,7,9),true,(181631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[162, 5, 40, 25, 14, 15],⟨areaIndex (3,4,8),false,(230681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[4, 50, 33, 12, 222, 76, 49],⟨areaIndex (0,1,7),true,(261327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[5, 51, 34, 13, 16, 1],⟨areaIndex (3,4,7),false,(109433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[25, 182, 53, 189, 18, 0],⟨areaIndex (3,4,8),false,(218877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[26, 183, 54, 190, 189, 41],⟨areaIndex (5,8,9),true,(2899/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,3, true⟩,[164, 42, 5, 28, 171, 41],⟨areaIndex (1,3,7),false,(64967/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[165, 43, 6, 29, 165],⟨areaIndex (3,5,7),false,(219159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[166, 44, 7, 30, 166],⟨areaIndex (5,7,9),false,(41171/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[167, 3, 29, 194, 167],⟨areaIndex (3,8,9),false,(535571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,5, true⟩,[0, 185, 9, 59, 223, 216, 61],⟨areaIndex (0,5,7),true,(16257/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,4, true⟩,[1, 186, 10, 60, 207, 13, 55],⟨areaIndex (2,4,7),false,(271029/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(271029/1000000)⟩, ⟨areaIndex (0,5,7),true,(16257/125000)⟩, ⟨areaIndex (3,8,9),false,(535571/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(41171/125000)⟩, ⟨areaIndex (3,5,7),false,(219159/500000)⟩, ⟨areaIndex (1,3,7),false,(64967/200000)⟩,
   ⟨areaIndex (5,8,9),true,(2899/15625)⟩, ⟨areaIndex (3,4,8),false,(218877/1000000)⟩, ⟨areaIndex (3,4,7),false,(109433/500000)⟩,
   ⟨areaIndex (0,1,7),true,(261327/1000000)⟩, ⟨areaIndex (3,4,8),false,(230681/1000000)⟩, ⟨areaIndex (3,7,9),true,(181631/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 187, 11, 61, 81, 51, 55],⟨areaIndex (2,5,7),true,(122541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,9, false⟩,[3, 188, 12, 62, 200, 40],⟨areaIndex (4,7,9),false,(301451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[32, 192, 62, 18, 88, 232, 11],⟨areaIndex (0,1,8),true,(245487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[171, 51, 23, 34, 73, 30, 219],⟨areaIndex (1,2,7),true,(103153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,1, false⟩,[43, 191, 24, 64, 90, 1, 76],⟨areaIndex (0,1,7),true,(278971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,5, true⟩,[44, 192, 25, 65, 87, 57, 58],⟨areaIndex (1,5,7),true,(8991/31250)⟩⟩,
   .regular ⟨.polynomial 50,[51, 50],⟨areaIndex (0,1,4),true,(368251/500000)⟩⟩, .regular ⟨.polynomial 52,[52, 194],⟨areaIndex (0,4,9),true,(140431/200000)⟩⟩,
   .regular ⟨.polynomial 53,[52, 198],⟨areaIndex (1,3,5),true,(727197/1000000)⟩⟩, .regular ⟨.polynomial 54,[53, 199],⟨areaIndex (1,4,5),true,(727197/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[195, 5, 220],⟨areaIndex (0,4,7),false,(91357/200000)⟩⟩, .regular ⟨.polynomial 58,[235, 232, 28],⟨areaIndex (0,3,4),true,(83707/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(83707/250000)⟩, ⟨areaIndex (0,4,7),false,(91357/200000)⟩, ⟨areaIndex (1,4,5),true,(727197/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(727197/1000000)⟩, ⟨areaIndex (0,4,9),true,(140431/200000)⟩, ⟨areaIndex (0,1,4),true,(368251/500000)⟩,
   ⟨areaIndex (1,5,7),true,(8991/31250)⟩, ⟨areaIndex (0,1,7),true,(278971/1000000)⟩, ⟨areaIndex (1,2,7),true,(103153/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(245487/1000000)⟩, ⟨areaIndex (4,7,9),false,(301451/1000000)⟩, ⟨areaIndex (2,5,7),true,(122541/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 76,[24, 11, 46],⟨areaIndex (2,3,5),true,(180647/250000)⟩⟩, .regular ⟨.polynomial 77,[25, 56, 74],⟨areaIndex (2,3,8),true,(398923/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[36, 57, 74],⟨areaIndex (2,4,8),true,(345719/1000000)⟩⟩, .regular ⟨.polynomial 59,[76, 26, 202],⟨areaIndex (3,8,9),true,(391739/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[32, 76, 206],⟨areaIndex (4,5,7),true,(32319/100000)⟩⟩, .regular ⟨.polynomial 61,[77, 37, 204],⟨areaIndex (4,8,9),true,(176773/500000)⟩⟩,
   .regular ⟨.polynomial 3,[250, 10, 11, 89, 202],⟨areaIndex (0,1,9),true,(19281/125000)⟩⟩, .regular ⟨.polynomial 79,[43, 199, 12, 61, 59],⟨areaIndex (0,1,9),false,(20173/31250)⟩⟩,
   .regular ⟨.polynomial 80,[252, 69, 13, 236, 0],⟨areaIndex (1,2,4),true,(133147/1000000)⟩⟩, .regular ⟨.polynomial 7,[48, 227, 237, 8, 56],⟨areaIndex (1,2,3),true,(1897/15625)⟩⟩,
   .regular ⟨.polynomial 8,[0, 218, 13, 228, 138],⟨areaIndex (1,3,9),true,(8373/50000)⟩⟩, .regular ⟨.polynomial 12,[208, 21, 15, 233, 63],⟨areaIndex (1,4,9),false,(599453/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(599453/1000000)⟩, ⟨areaIndex (1,3,9),true,(8373/50000)⟩, ⟨areaIndex (1,2,3),true,(1897/15625)⟩,
   ⟨areaIndex (1,2,4),true,(133147/1000000)⟩, ⟨areaIndex (0,1,9),false,(20173/31250)⟩, ⟨areaIndex (0,1,9),true,(19281/125000)⟩,
   ⟨areaIndex (4,8,9),true,(176773/500000)⟩, ⟨areaIndex (4,5,7),true,(32319/100000)⟩, ⟨areaIndex (3,8,9),true,(391739/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(345719/1000000)⟩, ⟨areaIndex (2,3,8),true,(398923/1000000)⟩, ⟨areaIndex (2,3,5),true,(180647/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 81,[15, 214, 18, 221, 28],⟨areaIndex (1,5,8),true,(107669/500000)⟩⟩, .regular ⟨.polynomial 82,[65, 53, 67, 235, 49],⟨areaIndex (4,7,9),true,(37381/250000)⟩⟩,
   .regular ⟨.polynomial 63,[60, 213, 37, 216, 29],⟨areaIndex (3,7,8),true,(13687/100000)⟩⟩, .regular ⟨.polynomial 64,[10, 214, 1, 217, 30],⟨areaIndex (4,7,8),true,(5339/40000)⟩⟩,
   .regular ⟨.polynomial 16,[252, 65, 249, 66, 35],⟨areaIndex (0,1,8),true,(300997/1000000)⟩⟩, .regular ⟨.polynomial 83,[250, 4, 247, 66, 48],⟨areaIndex (4,5,8),true,(25309/200000)⟩⟩,
   .regular ⟨.polynomial 84,[254, 15, 251, 16, 37],⟨areaIndex (0,2,8),true,(63279/200000)⟩⟩, .regular ⟨.polynomial 85,[255, 1, 252, 228, 38],⟨areaIndex (0,5,8),true,(93283/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[256, 4, 253, 5, 39],⟨areaIndex (0,7,8),true,(28717/250000)⟩⟩, .regular ⟨.polynomial 65,[257, 15, 254, 17, 40],⟨areaIndex (0,8,9),true,(79167/250000)⟩⟩,
   .regular ⟨.polynomial 65,[258, 16, 255, 18, 52],⟨areaIndex (3,4,8),true,(168661/1000000)⟩⟩, .regular ⟨.polynomial 87,[16, 91, 27, 251, 11],⟨areaIndex (0,2,9),true,(16633/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(16633/125000)⟩, ⟨areaIndex (3,4,8),true,(168661/1000000)⟩, ⟨areaIndex (0,8,9),true,(79167/250000)⟩,
   ⟨areaIndex (0,7,8),true,(28717/250000)⟩, ⟨areaIndex (0,5,8),true,(93283/1000000)⟩, ⟨areaIndex (0,2,8),true,(63279/200000)⟩,
   ⟨areaIndex (4,5,8),true,(25309/200000)⟩, ⟨areaIndex (0,1,8),true,(300997/1000000)⟩, ⟨areaIndex (4,7,8),true,(5339/40000)⟩,
   ⟨areaIndex (3,7,8),true,(13687/100000)⟩, ⟨areaIndex (4,7,9),true,(37381/250000)⟩, ⟨areaIndex (1,5,8),true,(107669/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[0, 235, 28, 242, 218],⟨areaIndex (2,4,9),true,(2467/25000)⟩⟩, .regular ⟨.polynomial 88,[253, 230, 90, 0, 13],⟨areaIndex (2,5,9),true,(138587/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[228, 30, 225, 261, 86, 259, 27],⟨areaIndex (5,8,9),true,(201421/1000000)⟩⟩, .regular ⟨.polynomial 89,[18, 81, 2, 34, 255, 79, 62],⟨areaIndex (1,4,9),true,(209961/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[239, 11, 0, 264, 17, 261, 58],⟨areaIndex (1,3,4),true,(153529/1000000)⟩⟩, .regular ⟨.polynomial 91,[251, 7, 69, 262, 1, 8, 60],⟨areaIndex (4,7,9),true,(32819/200000)⟩⟩,
   .regular ⟨.polynomial 92,[0, 266, 53, 263, 241, 9, 60],⟨areaIndex (3,4,7),true,(52117/500000)⟩⟩, .regular ⟨.polynomial 26,[233, 3, 230, 33, 4, 253, 58],⟨areaIndex (5,7,9),true,(224201/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[15, 57, 10, 40, 25, 87, 67],⟨areaIndex (1,8,9),true,(185663/1000000)⟩⟩, .regular ⟨.polynomial 94,[277, 3, 261, 85, 9, 255, 45],⟨areaIndex (0,1,9),true,(207593/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[73, 4, 8, 256, 262, 29, 46],⟨areaIndex (1,5,9),true,(112269/500000)⟩⟩, .regular ⟨.polynomial 96,[40, 237, 84, 48, 268, 41, 66],⟨areaIndex (4,5,7),true,(343879/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(343879/1000000)⟩, ⟨areaIndex (1,5,9),true,(112269/500000)⟩, ⟨areaIndex (0,1,9),true,(207593/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(185663/1000000)⟩, ⟨areaIndex (5,7,9),true,(224201/1000000)⟩, ⟨areaIndex (3,4,7),true,(52117/500000)⟩,
   ⟨areaIndex (4,7,9),true,(32819/200000)⟩, ⟨areaIndex (1,3,4),true,(153529/1000000)⟩, ⟨areaIndex (1,4,9),true,(209961/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(201421/1000000)⟩, ⟨areaIndex (2,5,9),true,(138587/1000000)⟩, ⟨areaIndex (2,4,9),true,(2467/25000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 97,[41, 4, 8, 49, 2, 0, 228],⟨areaIndex (1,5,7),true,(149873/500000)⟩⟩, .regular ⟨.polynomial 69,[27, 5, 255, 0, 265, 83, 70],⟨areaIndex (1,3,9),true,(51551/250000)⟩⟩,
   .regular ⟨.polynomial 98,[29, 6, 13, 1, 266, 2, 71],⟨areaIndex (1,4,9),true,(56581/250000)⟩⟩, .regular ⟨.polynomial 33,[10, 7, 8, 4, 261, 247, 219],⟨areaIndex (1,3,7),true,(144801/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[43, 239, 5, 25, 2, 242, 222],⟨areaIndex (1,7,8),true,(144377/1000000)⟩⟩, .regular ⟨.polynomial 70,[41, 240, 274, 64, 277, 11, 60],⟨areaIndex (0,7,9),true,(72291/250000)⟩⟩,
   .regular ⟨.polynomial 99,[47, 241, 264, 20, 94, 9, 93],⟨areaIndex (0,1,7),true,(296761/1000000)⟩⟩, .regular ⟨.polynomial 100,[24, 276, 40],⟨areaIndex (0,2,4),true,(377557/500000)⟩⟩,
   .regular ⟨.polynomial 38,[280, 277, 21],⟨areaIndex (0,3,4),true,(354661/1000000)⟩⟩, .regular ⟨.polynomial 101,[281, 25, 254],⟨areaIndex (0,3,5),true,(279283/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[279, 25, 30],⟨areaIndex (0,4,7),true,(341343/1000000)⟩⟩, .regular ⟨.polynomial 102,[0, 5, 17],⟨areaIndex (0,4,9),true,(397301/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(397301/500000)⟩, ⟨areaIndex (0,4,7),true,(341343/1000000)⟩, ⟨areaIndex (0,3,5),true,(279283/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(354661/1000000)⟩, ⟨areaIndex (0,2,4),true,(377557/500000)⟩, ⟨areaIndex (0,1,7),true,(296761/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(72291/250000)⟩, ⟨areaIndex (1,7,8),true,(144377/1000000)⟩, ⟨areaIndex (1,3,7),true,(144801/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(56581/250000)⟩, ⟨areaIndex (1,3,9),true,(51551/250000)⟩, ⟨areaIndex (1,5,7),true,(149873/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 71,[281, 240, 26],⟨areaIndex (4,8,9),false,(470469/1000000)⟩⟩, .regular ⟨.polynomial 103,[66, 271, 69],⟨areaIndex (1,3,4),false,(450701/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[237, 272, 13],⟨areaIndex (4,5,7),false,(488831/1000000)⟩⟩, .regular ⟨.polynomial 41,[273, 10, 35],⟨areaIndex (1,4,8),true,(92713/250000)⟩⟩,
   .regular ⟨.polynomial 74,[261, 37, 254],⟨areaIndex (3,5,7),true,(32287/100000)⟩⟩, .regular ⟨.polynomial 42,[235, 76, 21],⟨areaIndex (3,5,7),false,(16331/40000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 236, 22],⟨areaIndex (3,7,9),false,(66759/250000)⟩⟩, .regular ⟨.polynomial 42,[2, 78, 23],⟨areaIndex (3,5,9),true,(364351/500000)⟩⟩,
   .regular ⟨.polynomial 44,[38, 40, 258],⟨areaIndex (4,5,7),true,(17651/50000)⟩⟩, .regular ⟨.polynomial 44,[6, 41, 259],⟨areaIndex (4,5,8),false,(65589/250000)⟩⟩,
   .regular ⟨.polynomial 46,[42, 28, 257],⟨areaIndex (4,8,9),true,(39057/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[256, 281, 12, 16, 303, 255],⟨areaIndex (0,2,7),false,(381247/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(381247/1000000)⟩, ⟨areaIndex (4,8,9),true,(39057/100000)⟩, ⟨areaIndex (4,5,8),false,(65589/250000)⟩,
   ⟨areaIndex (4,5,7),true,(17651/50000)⟩, ⟨areaIndex (3,5,9),true,(364351/500000)⟩, ⟨areaIndex (3,7,9),false,(66759/250000)⟩,
   ⟨areaIndex (3,5,7),false,(16331/40000)⟩, ⟨areaIndex (3,5,7),true,(32287/100000)⟩, ⟨areaIndex (1,4,8),true,(92713/250000)⟩,
   ⟨areaIndex (4,5,7),false,(488831/1000000)⟩, ⟨areaIndex (1,3,4),false,(450701/1000000)⟩, ⟨areaIndex (4,8,9),false,(470469/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[257, 282, 13, 17, 16, 51],⟨areaIndex (2,4,7),true,(5583/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,4,9, true⟩,[258, 283, 14, 18, 13, 22],⟨areaIndex (4,7,9),true,(11399/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[259, 10, 295, 45, 17, 33],⟨areaIndex (3,4,8),true,(43983/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[255, 4, 41, 296, 261, 13, 25],⟨areaIndex (1,3,8),false,(9504/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, true⟩,[256, 5, 42, 297, 261, 25],⟨areaIndex (1,4,8),false,(41909/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[257, 6, 43, 298, 261, 40],⟨areaIndex (2,4,8),false,(115203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 51, 25, 26, 308, 20, 46],⟨areaIndex (0,5,7),true,(137283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[254, 10, 30, 289, 29, 278, 11],⟨areaIndex (3,7,9),true,(205393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,4,5, true⟩,[3, 52, 27, 290, 255, 10],⟨areaIndex (4,5,7),false,(220231/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[15, 271, 54, 278, 251, 14],⟨areaIndex (3,8,9),false,(31503/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,4, true⟩,[0, 269, 2, 55, 290, 4, 45],⟨areaIndex (2,4,7),false,(40403/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[1, 270, 3, 56, 8, 12],⟨areaIndex (4,7,8),true,(34629/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(34629/250000)⟩, ⟨areaIndex (2,4,7),false,(40403/200000)⟩, ⟨areaIndex (3,8,9),false,(31503/62500)⟩,
   ⟨areaIndex (4,5,7),false,(220231/500000)⟩, ⟨areaIndex (3,7,9),true,(205393/1000000)⟩, ⟨areaIndex (0,5,7),true,(137283/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(115203/250000)⟩, ⟨areaIndex (1,4,8),false,(41909/100000)⟩, ⟨areaIndex (1,3,8),false,(9504/15625)⟩,
   ⟨areaIndex (3,4,8),true,(43983/250000)⟩, ⟨areaIndex (4,7,9),true,(11399/62500)⟩, ⟨areaIndex (2,4,7),true,(5583/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[3, 274, 0, 54, 25, 5],⟨areaIndex (0,7,8),true,(28811/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[24, 272, 11, 1, 29, 54, 49],⟨areaIndex (0,2,7),true,(163549/500000)⟩⟩,
   .regular ⟨.polynomial 105,[0, 27, 13],⟨areaIndex (0,2,4),true,(50501/62500)⟩⟩, .regular ⟨.polynomial 106,[308, 2, 3],⟨areaIndex (0,4,7),true,(8669/25000)⟩⟩,
   .regular ⟨.polynomial 107,[16, 268, 1, 34, 0],⟨areaIndex (0,2,9),false,(58773/200000)⟩⟩, .regular ⟨.polynomial 6,[321, 52, 2, 305, 0],⟨areaIndex (1,2,4),true,(286943/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 300, 2, 0, 7],⟨areaIndex (0,1,4),true,(864519/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(864519/1000000)⟩, ⟨areaIndex (1,2,4),true,(286943/1000000)⟩, ⟨areaIndex (0,2,9),false,(58773/200000)⟩,
   ⟨areaIndex (0,4,7),true,(8669/25000)⟩, ⟨areaIndex (0,2,4),true,(50501/62500)⟩, ⟨areaIndex (0,2,7),true,(163549/500000)⟩,
   ⟨areaIndex (0,7,8),true,(28811/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 276)
    (index := areaIndex (0,1,4)) (low := (864519/1000000))
    (high := (103594493947/125000000000)) hb22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmppppStage0
