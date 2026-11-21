module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((142727/1000000),(763437/1000000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(763429/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(180689/250000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(855357076369/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,4),false,(151828516159/200000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(33031734023/40000000000)⟩, ⟨areaIndex (0,1,4),false,(831735745397/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(87759157513/100000000000)⟩,
   ⟨areaIndex (0,1,2),false,(325083307711/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (855357076369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (151828516159/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898825378733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (33031734023/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (831735745397/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (87759157513/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (325083307711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147030451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,1,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (0,4,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (0,4,9) 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨0,1,4,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 1 2 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 0 3 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 7 0 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 0 2 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 7 0 4 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 3 0 1 4 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 5 0 1 4 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 0 1 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 7 0 3 4 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 8 0 4 7 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 3 9 0 2 4 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 8 1 2 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 9 0 1 2 4

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,1,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,2,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,3,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,3,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (0,4,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,2,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,5,8) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (3,4,5) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 0 4 1 2 5 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 0 7 1 2 4 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 1 7 2 3 4 5

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 1 7 2 4 5 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 7 0 1 4 5

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 7 8 0 2 4 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 7 8 2 3 4 5

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,1,2,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,2,3,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,4,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,4,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,7,8,9)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,3,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,4,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (4,5,7,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def terms78 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms79 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation80 : Relation := .fan (0,1,3) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (0,8,9) 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨0,1,3,5,8⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨0,1,5,8,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨5,0,1,2,8⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 0 7 1 2 3 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 5 8 1 3 4 9

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 7 9 0 1 2 8

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (1,2,5,8)

def clause90 : Clause := [(relation90.index facts true).getD []]

def terms91 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause91 : Clause := [(terms91.index facts).getD []]

theorem clause91_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause91).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms91 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms91,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation92 : Relation := .plucker ⟨0,1,2,5,8⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 2 8 0 3 5 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (1,3,5,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (1,7,8,9)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .fan (0,2,3) 7

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 0 8 1 3 4 9

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 1 7 0 2 3 4

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 7 8 0 2 3 4

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (1,5,8,9)

def clause104 : Clause := [(relation104.index facts true).getD []]

def terms105 : SignedPoly := [((1),[(1,2,3),(1,2,7)]), ((-1023/1000),[(1,2,3)]), ((1023/1000),[(2,3,7)])]

def clause105 : Clause := [(terms105.index facts).getD []]

theorem clause105_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause105).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms105 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 4) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms105,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation106 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .affine (0,4,8,9)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (2,3,5,7)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .fan (2,3,5) 7

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .six 5 8 0 1 2 4

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .six 5 8 1 2 3 4

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .affine (0,1,7,9)

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .affine (1,2,4,7)

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .affine (1,3,4,7)

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .affine (0,1,2,4)

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .affine (0,1,4,9)

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .affine (0,2,4,8)

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .fan (1,4,5) 8

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .fan (2,4,5) 8

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .six 2 3 0 1 4 7

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .affine (1,2,3,4)

def clause126 : Clause := [(relation126.index facts false).getD []]

def terms127 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause127 : Clause := [(terms127.index facts).getD []]

theorem clause127_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause127).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms127 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms127,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation128 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .six 0 8 2 3 4 9

def clause133 : Clause := [(relation133.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   clause78_holds S hs,
   clause79_holds S hs,
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   clause91_holds S hs,
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   clause105_holds S hs,
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   clause127_holds S hs,
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 30],⟨areaIndex (0,7,8),false,(115943/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 18],⟨areaIndex (7,8,9),false,(280287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 48, 33],⟨areaIndex (0,1,8),false,(57467/125000)⟩⟩, .regular ⟨.polynomial 2,[16, 61, 49],⟨areaIndex (1,4,8),false,(80717/125000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 59, 50],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 52, 47],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 52, 47],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 6,[4, 17, 68, 53, 67],⟨areaIndex (0,2,8),false,(571533/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[69, 53, 68, 62, 18],⟨areaIndex (0,1,9),true,(146423/1000000)⟩⟩, .regular ⟨.polynomial 8,[68, 54, 0, 57, 22],⟨areaIndex (0,5,9),true,(93971/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[70, 51, 1, 56, 17],⟨areaIndex (0,1,8),true,(235467/1000000)⟩⟩, .regular ⟨.polynomial 10,[68, 53, 65, 58, 18],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,8),true,(235467/1000000)⟩, ⟨areaIndex (0,5,9),true,(93971/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(146423/1000000)⟩, ⟨areaIndex (0,2,8),false,(571533/1000000)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(508137/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (1,4,8),false,(80717/125000)⟩,
   ⟨areaIndex (0,1,8),false,(57467/125000)⟩, ⟨areaIndex (7,8,9),false,(280287/1000000)⟩, ⟨areaIndex (0,7,8),false,(115943/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[72, 42, 1, 44, 8],⟨areaIndex (0,1,7),true,(133863/1000000)⟩⟩, .regular ⟨.polynomial 12,[74, 38, 70, 50, 19],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 12,[75, 39, 71, 51, 23],⟨areaIndex (1,2,4),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 13,[72, 46, 61, 0, 28],⟨areaIndex (2,4,8),true,(244589/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 47, 62, 49, 29],⟨areaIndex (4,5,8),true,(21759/200000)⟩⟩, .regular ⟨.polynomial 15,[4, 39, 5, 47, 16],⟨areaIndex (1,2,7),true,(2373/25000)⟩⟩,
   .regular ⟨.polynomial 16,[68, 49, 64, 53, 15],⟨areaIndex (3,4,8),true,(112877/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 38, 64, 46, 27],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 66, 43, 80, 58, 68, 30],⟨areaIndex (1,5,8),true,(258879/1000000)⟩⟩, .regular ⟨.polynomial 19,[73, 52, 39, 81, 65, 57, 25],⟨areaIndex (0,3,8),true,(23631/200000)⟩⟩,
   .regular ⟨.polynomial 20,[79, 52, 68, 4, 77, 54, 17],⟨areaIndex (0,1,7),true,(1949/10000)⟩⟩, .regular ⟨.polynomial 21,[3, 0, 68, 5, 9, 55, 33],⟨areaIndex (1,7,9),true,(52633/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(52633/500000)⟩, ⟨areaIndex (0,1,7),true,(1949/10000)⟩, ⟨areaIndex (0,3,8),true,(23631/200000)⟩,
   ⟨areaIndex (1,5,8),true,(258879/1000000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (3,4,8),true,(112877/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2373/25000)⟩, ⟨areaIndex (4,5,8),true,(21759/200000)⟩, ⟨areaIndex (2,4,8),true,(244589/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(52731/500000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,1,7),true,(133863/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[70, 0, 65, 56, 69, 54, 17],⟨areaIndex (0,1,7),true,(39469/200000)⟩⟩, .regular ⟨.polynomial 23,[85, 52, 70, 65, 16, 54, 36],⟨areaIndex (1,4,9),true,(32581/200000)⟩⟩,
   .regular ⟨.polynomial 24,[86, 49, 57, 82, 72, 65, 28],⟨areaIndex (0,1,8),true,(258879/1000000)⟩⟩, .regular ⟨.polynomial 25,[87, 49, 58, 15, 73, 9, 24],⟨areaIndex (2,4,7),true,(6937/31250)⟩⟩,
   .regular ⟨.polynomial 26,[81, 49, 47, 16, 77, 0, 35],⟨areaIndex (2,3,7),true,(13839/125000)⟩⟩, .regular ⟨.polynomial 27,[76, 49, 71, 13, 74, 51, 21],⟨areaIndex (4,7,9),true,(99063/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 79, 77, 57, 18, 49, 40],⟨areaIndex (3,7,9),true,(110531/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 61, 5, 53, 68, 48, 29],⟨areaIndex (1,2,4),true,(57907/500000)⟩⟩,
   .regular ⟨.polynomial 30,[93, 2, 0, 74, 92, 53, 42],⟨areaIndex (1,7,9),true,(10633/100000)⟩⟩, .regular ⟨.polynomial 31,[46, 6, 79],⟨areaIndex (1,4,8),false,(479857/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 85, 5],⟨areaIndex (0,2,3),true,(76631/250000)⟩⟩, .regular ⟨.polynomial 33,[23, 78, 57],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,2,3),true,(76631/250000)⟩, ⟨areaIndex (1,4,8),false,(479857/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(10633/100000)⟩, ⟨areaIndex (1,2,4),true,(57907/500000)⟩, ⟨areaIndex (3,7,9),true,(110531/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(99063/500000)⟩, ⟨areaIndex (2,3,7),true,(13839/125000)⟩, ⟨areaIndex (2,4,7),true,(6937/31250)⟩,
   ⟨areaIndex (0,1,8),true,(258879/1000000)⟩, ⟨areaIndex (1,4,9),true,(32581/200000)⟩, ⟨areaIndex (0,1,7),true,(39469/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[14, 82, 17],⟨areaIndex (0,3,4),true,(5063/15625)⟩⟩, .regular ⟨.polynomial 35,[88, 79, 6],⟨areaIndex (0,3,9),true,(296531/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 68, 60],⟨areaIndex (1,2,8),true,(7023/25000)⟩⟩, .regular ⟨.polynomial 37,[41, 23, 22],⟨areaIndex (2,5,8),false,(528193/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[42, 63, 23],⟨areaIndex (2,4,8),false,(246891/500000)⟩⟩, .regular ⟨.polynomial 38,[22, 59, 24],⟨areaIndex (3,4,5),true,(19667/62500)⟩⟩,
   .support 39 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [3, 2] ⟨areaIndex (1,2,5),true,(33969/250000)⟩, .support 40 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [4, 9] ⟨areaIndex (1,2,4),true,(149149/1000000)⟩,
   .regular ⟨.polynomial 41,[2],⟨areaIndex (2,3,5),false,(42833/62500)⟩⟩, .regular ⟨.polynomial 42,[71],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[59, 78, 93, 21, 11, 86, 75],⟨areaIndex (2,3,7),true,(122907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[60, 79, 94, 22, 33, 84, 27],⟨areaIndex (2,7,9),true,(46591/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(46591/500000)⟩, ⟨areaIndex (2,3,7),true,(122907/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(42833/62500)⟩, ⟨areaIndex (1,2,4),true,(149149/1000000)⟩, ⟨areaIndex (1,2,5),true,(33969/250000)⟩,
   ⟨areaIndex (3,4,5),true,(19667/62500)⟩, ⟨areaIndex (2,4,8),false,(246891/500000)⟩, ⟨areaIndex (2,5,8),false,(528193/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(7023/25000)⟩, ⟨areaIndex (0,3,9),true,(296531/1000000)⟩, ⟨areaIndex (0,3,4),true,(5063/15625)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[61, 79, 94, 21, 109, 58],⟨areaIndex (0,2,8),false,(476887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[62, 80, 95, 22, 40, 56],⟨areaIndex (0,8,9),false,(470117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[63, 81, 96, 23, 109, 54],⟨areaIndex (1,5,8),false,(456089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[64, 82, 97, 24, 108, 7],⟨areaIndex (2,4,8),true,(124737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[65, 83, 98, 25, 108, 9, 54],⟨areaIndex (2,5,8),false,(440897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[66, 84, 99, 26, 16, 89],⟨areaIndex (3,4,8),true,(62567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[67, 85, 100, 27, 16, 88, 73],⟨areaIndex (3,8,9),true,(161273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[68, 86, 101, 28, 100, 29],⟨areaIndex (4,8,9),true,(62753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[69, 87, 102, 29, 98, 23, 50],⟨areaIndex (7,8,9),false,(29723/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[68, 10, 108, 45, 101, 80, 75],⟨areaIndex (5,7,8),true,(22449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,9, true⟩,[68, 6, 104, 22, 70, 95, 61],⟨areaIndex (1,8,9),false,(746947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[10, 81, 102, 47, 21, 86, 4],⟨areaIndex (3,7,9),true,(14741/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(14741/100000)⟩, ⟨areaIndex (1,8,9),false,(746947/1000000)⟩, ⟨areaIndex (5,7,8),true,(22449/200000)⟩,
   ⟨areaIndex (7,8,9),false,(29723/125000)⟩, ⟨areaIndex (4,8,9),true,(62753/250000)⟩, ⟨areaIndex (3,8,9),true,(161273/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(62567/500000)⟩, ⟨areaIndex (2,5,8),false,(440897/1000000)⟩, ⟨areaIndex (2,4,8),true,(124737/500000)⟩,
   ⟨areaIndex (1,5,8),false,(456089/1000000)⟩, ⟨areaIndex (0,8,9),false,(470117/1000000)⟩, ⟨areaIndex (0,2,8),false,(476887/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[11, 82, 103, 48, 105, 40, 4],⟨areaIndex (4,7,9),true,(3818/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[68, 0, 103, 108, 118, 47],⟨areaIndex (0,2,7),true,(51617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[12, 78, 104, 105, 123, 23, 99],⟨areaIndex (1,2,7),true,(65087/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[4, 79, 30, 93, 122, 107, 53],⟨areaIndex (0,5,7),true,(291/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[66, 47, 87, 12, 125, 124, 123],⟨areaIndex (0,1,8),true,(283203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[67, 48, 88, 13, 19, 20],⟨areaIndex (2,3,8),false,(480703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[67, 49, 84, 12, 117, 113, 2],⟨areaIndex (0,7,8),true,(122643/1000000)⟩⟩, .regular ⟨.polynomial 0,[0, 97],⟨areaIndex (0,1,4),true,(722493/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[98, 10],⟨areaIndex (1,4,5),true,(142419/200000)⟩⟩, .regular ⟨.polynomial 2,[82, 4, 115],⟨areaIndex (1,4,8),false,(455533/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 3, 92],⟨areaIndex (0,2,8),true,(318877/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 4, 93],⟨areaIndex (0,2,7),false,(65311/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(65311/250000)⟩, ⟨areaIndex (0,2,8),true,(318877/1000000)⟩, ⟨areaIndex (1,4,8),false,(455533/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(142419/200000)⟩, ⟨areaIndex (0,1,4),true,(722493/1000000)⟩, ⟨areaIndex (0,7,8),true,(122643/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(480703/1000000)⟩, ⟨areaIndex (0,1,8),true,(283203/1000000)⟩, ⟨areaIndex (0,5,7),true,(291/3125)⟩,
   ⟨areaIndex (1,2,7),true,(65087/500000)⟩, ⟨areaIndex (0,2,7),true,(51617/500000)⟩, ⟨areaIndex (4,7,9),true,(3818/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[50, 118, 18],⟨areaIndex (0,3,4),true,(336289/1000000)⟩⟩, .regular ⟨.polynomial 46,[124, 115, 13],⟨areaIndex (0,3,9),true,(33341/100000)⟩⟩,
   .regular ⟨.polynomial 47,[120, 7, 91],⟨areaIndex (0,4,7),true,(308643/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 105, 97],⟨areaIndex (1,2,8),true,(158087/500000)⟩⟩,
   .regular ⟨.polynomial 49,[100, 98, 18],⟨areaIndex (2,5,8),true,(59649/200000)⟩⟩, .regular ⟨.polynomial 50,[23, 95, 60],⟨areaIndex (3,4,5),true,(326929/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[139, 123, 10, 64, 88],⟨areaIndex (0,1,9),true,(150521/1000000)⟩⟩, .regular ⟨.polynomial 8,[138, 124, 0, 127, 92],⟨areaIndex (0,5,9),true,(94429/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 110, 15, 112, 10],⟨areaIndex (0,1,7),true,(205319/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 111, 113, 60, 11],⟨areaIndex (1,5,7),true,(19823/100000)⟩⟩,
   .regular ⟨.polynomial 52,[39, 62, 119, 108, 88],⟨areaIndex (2,5,9),true,(12437/125000)⟩⟩, .regular ⟨.polynomial 53,[112, 0, 110, 109, 38],⟨areaIndex (2,4,9),true,(111369/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(111369/1000000)⟩, ⟨areaIndex (2,5,9),true,(12437/125000)⟩, ⟨areaIndex (1,5,7),true,(19823/100000)⟩,
   ⟨areaIndex (0,1,7),true,(205319/1000000)⟩, ⟨areaIndex (0,5,9),true,(94429/1000000)⟩, ⟨areaIndex (0,1,9),true,(150521/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(326929/1000000)⟩, ⟨areaIndex (2,5,8),true,(59649/200000)⟩, ⟨areaIndex (1,2,8),true,(158087/500000)⟩,
   ⟨areaIndex (0,4,7),true,(308643/1000000)⟩, ⟨areaIndex (0,3,9),true,(33341/100000)⟩, ⟨areaIndex (0,3,4),true,(336289/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[16, 113, 11, 40, 94],⟨areaIndex (1,3,4),true,(153947/1000000)⟩⟩, .regular ⟨.polynomial 55,[17, 1, 130, 41, 95],⟨areaIndex (1,4,9),true,(41737/200000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 117, 132, 1, 99],⟨areaIndex (3,4,8),true,(130019/1000000)⟩⟩, .regular ⟨.polynomial 14,[135, 118, 133, 18, 100],⟨areaIndex (4,5,8),true,(55409/500000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 107, 2, 10, 88],⟨areaIndex (1,3,4),true,(79549/500000)⟩⟩, .regular ⟨.polynomial 58,[115, 108, 5, 11, 89],⟨areaIndex (2,3,4),true,(119459/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[146, 108, 134, 118, 37],⟨areaIndex (0,3,5),true,(107357/1000000)⟩⟩, .regular ⟨.polynomial 60,[137, 121, 24, 122, 88],⟨areaIndex (4,7,8),true,(93241/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 4, 123, 15, 41],⟨areaIndex (2,4,8),true,(51853/200000)⟩⟩, .regular ⟨.polynomial 62,[14, 9, 138, 130, 96],⟨areaIndex (0,2,9),true,(47527/500000)⟩⟩,
   .regular ⟨.polynomial 18,[51, 140, 17, 26, 18, 142, 104],⟨areaIndex (1,5,8),true,(292113/1000000)⟩⟩, .regular ⟨.polynomial 63,[52, 140, 12, 27, 132, 143, 105],⟨areaIndex (1,5,9),true,(198317/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(198317/1000000)⟩, ⟨areaIndex (1,5,8),true,(292113/1000000)⟩, ⟨areaIndex (0,2,9),true,(47527/500000)⟩,
   ⟨areaIndex (2,4,8),true,(51853/200000)⟩, ⟨areaIndex (4,7,8),true,(93241/1000000)⟩, ⟨areaIndex (0,3,5),true,(107357/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(119459/1000000)⟩, ⟨areaIndex (1,3,4),true,(79549/500000)⟩, ⟨areaIndex (4,5,8),true,(55409/500000)⟩,
   ⟨areaIndex (3,4,8),true,(130019/1000000)⟩, ⟨areaIndex (1,4,9),true,(41737/200000)⟩, ⟨areaIndex (1,3,4),true,(153947/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[52, 138, 12, 15, 133, 21, 24],⟨areaIndex (1,4,9),true,(3914/15625)⟩⟩, .regular ⟨.polynomial 19,[6, 128, 115, 29, 141, 8, 101],⟨areaIndex (0,3,8),true,(126977/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[155, 128, 144, 35, 27, 130, 57],⟨areaIndex (0,1,7),true,(53821/250000)⟩⟩, .regular ⟨.polynomial 21,[15, 0, 144, 36, 5, 131, 109],⟨areaIndex (1,7,9),true,(1397/10000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 18, 22, 37, 128, 132, 102],⟨areaIndex (1,3,7),true,(119017/1000000)⟩⟩, .regular ⟨.polynomial 66,[127, 131, 13, 38, 24, 133, 60],⟨areaIndex (1,5,7),true,(6753/31250)⟩⟩,
   .regular ⟨.polynomial 24,[34, 25, 133, 158, 148, 59, 104],⟨areaIndex (0,1,8),true,(288191/1000000)⟩⟩, .regular ⟨.polynomial 67,[35, 127, 151, 40, 162, 75, 107],⟨areaIndex (0,2,7),true,(113367/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 126, 135, 0, 150, 41, 101],⟨areaIndex (2,4,7),true,(48257/200000)⟩⟩, .regular ⟨.polynomial 26,[32, 57, 124, 1, 31, 0, 112],⟨areaIndex (2,3,7),true,(27797/200000)⟩⟩,
   .regular ⟨.polynomial 68,[22, 39, 151, 128, 12, 14, 116],⟨areaIndex (7,8,9),true,(49379/500000)⟩⟩, .regular ⟨.polynomial 29,[23, 137, 10, 129, 144, 15, 50],⟨areaIndex (1,2,4),true,(177997/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(177997/1000000)⟩, ⟨areaIndex (7,8,9),true,(49379/500000)⟩, ⟨areaIndex (2,3,7),true,(27797/200000)⟩,
   ⟨areaIndex (2,4,7),true,(48257/200000)⟩, ⟨areaIndex (0,2,7),true,(113367/1000000)⟩, ⟨areaIndex (0,1,8),true,(288191/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(6753/31250)⟩, ⟨areaIndex (1,3,7),true,(119017/1000000)⟩, ⟨areaIndex (1,7,9),true,(1397/10000)⟩,
   ⟨areaIndex (0,1,7),true,(53821/250000)⟩, ⟨areaIndex (0,3,8),true,(126977/1000000)⟩, ⟨areaIndex (1,4,9),true,(3914/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 69,[18, 50, 30, 130, 136, 16, 110],⟨areaIndex (3,7,8),true,(93693/1000000)⟩⟩, .regular ⟨.polynomial 70,[6, 60, 33],⟨areaIndex (0,1,2),true,(63739/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 161, 4],⟨areaIndex (0,2,3),true,(43169/125000)⟩⟩, .regular ⟨.polynomial 71,[62, 13, 45],⟨areaIndex (0,2,3),false,(830613/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 45, 134],⟨areaIndex (0,2,8),true,(32901/100000)⟩⟩, .regular ⟨.polynomial 34,[15, 159, 26],⟨areaIndex (0,3,4),true,(87499/250000)⟩⟩,
   .regular ⟨.polynomial 72,[160, 47, 22],⟨areaIndex (0,4,7),true,(77221/250000)⟩⟩, .regular ⟨.polynomial 73,[0, 122, 157],⟨areaIndex (4,7,9),false,(478253/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[49, 66, 9],⟨areaIndex (0,7,9),false,(62179/250000)⟩⟩, .regular ⟨.polynomial 75,[16, 147, 8],⟨areaIndex (1,3,8),true,(30571/100000)⟩⟩,
   .regular ⟨.polynomial 76,[150, 148, 26],⟨areaIndex (1,4,8),true,(279241/1000000)⟩⟩, .regular ⟨.polynomial 38,[32, 137, 31],⟨areaIndex (3,4,5),true,(333837/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(333837/1000000)⟩, ⟨areaIndex (1,4,8),true,(279241/1000000)⟩, ⟨areaIndex (1,3,8),true,(30571/100000)⟩,
   ⟨areaIndex (0,7,9),false,(62179/250000)⟩, ⟨areaIndex (4,7,9),false,(478253/1000000)⟩, ⟨areaIndex (0,4,7),true,(77221/250000)⟩,
   ⟨areaIndex (0,3,4),true,(87499/250000)⟩, ⟨areaIndex (0,2,8),true,(32901/100000)⟩, ⟨areaIndex (0,2,3),false,(830613/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(43169/125000)⟩, ⟨areaIndex (0,1,2),true,(63739/500000)⟩, ⟨areaIndex (3,7,8),true,(93693/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 77,[32, 28, 62],⟨areaIndex (4,5,7),true,(19769/62500)⟩⟩, .support 39 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [45, 68] ⟨areaIndex (1,2,5),true,(179907/1000000)⟩,
   .support 78 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [23, 5] ⟨areaIndex (0,1,9),true,(162943/1000000)⟩, .regular ⟨.polynomial 79,[13],⟨areaIndex (1,2,3),true,(63739/500000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,5),false,(666163/1000000)⟩⟩, .regular ⟨.polynomial 42,[35],⟨areaIndex (2,4,5),false,(880541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[139, 158, 11, 27, 15, 2, 36],⟨areaIndex (2,3,7),true,(29539/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[140, 8, 173, 24, 140],⟨areaIndex (0,1,8),false,(91899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[141, 9, 174, 25, 18, 138],⟨areaIndex (0,2,8),false,(59097/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[142, 10, 175, 26, 6, 136],⟨areaIndex (0,8,9),false,(93603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[143, 11, 176, 27, 189, 134],⟨areaIndex (1,5,8),false,(455807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[144, 12, 177, 28, 187, 9, 5],⟨areaIndex (2,5,8),false,(435119/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(435119/1000000)⟩, ⟨areaIndex (1,5,8),false,(455807/1000000)⟩, ⟨areaIndex (0,8,9),false,(93603/200000)⟩,
   ⟨areaIndex (0,2,8),false,(59097/125000)⟩, ⟨areaIndex (0,1,8),false,(91899/200000)⟩, ⟨areaIndex (2,3,7),true,(29539/200000)⟩,
   ⟨areaIndex (2,4,5),false,(880541/1000000)⟩, ⟨areaIndex (2,3,5),false,(666163/1000000)⟩, ⟨areaIndex (1,2,3),true,(63739/500000)⟩,
   ⟨areaIndex (0,1,9),true,(162943/1000000)⟩, ⟨areaIndex (1,2,5),true,(179907/1000000)⟩, ⟨areaIndex (4,5,7),true,(19769/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[145, 13, 178, 29, 18, 43],⟨areaIndex (3,4,8),true,(67647/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[146, 14, 179, 30, 181, 64],⟨areaIndex (4,5,8),true,(22169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[147, 15, 180, 31, 54, 38, 134],⟨areaIndex (5,8,9),false,(82597/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[148, 16, 181, 32, 177, 35, 19],⟨areaIndex (7,8,9),false,(217369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[24, 9, 187, 32, 180, 59, 154],⟨areaIndex (5,7,8),true,(5799/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[147, 44, 183, 24, 151, 13, 142],⟨areaIndex (1,3,8),false,(727359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[148, 45, 184, 25, 151, 30],⟨areaIndex (1,4,8),false,(51851/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,4, true⟩,[149, 46, 185, 26, 149],⟨areaIndex (2,4,8),false,(459567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,9, true⟩,[11, 162, 73, 36, 46, 10],⟨areaIndex (0,7,9),false,(114943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[11, 34, 183, 74, 31, 65, 178],⟨areaIndex (1,2,7),true,(72311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 33, 172, 41, 201, 51, 186],⟨areaIndex (0,5,7),true,(18967/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[147, 22, 41, 175, 19, 53, 171],⟨areaIndex (2,3,7),true,(30723/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(30723/200000)⟩, ⟨areaIndex (0,5,7),true,(18967/200000)⟩, ⟨areaIndex (1,2,7),true,(72311/500000)⟩,
   ⟨areaIndex (0,7,9),false,(114943/500000)⟩, ⟨areaIndex (2,4,8),false,(459567/1000000)⟩, ⟨areaIndex (1,4,8),false,(51851/125000)⟩,
   ⟨areaIndex (1,3,8),false,(727359/1000000)⟩, ⟨areaIndex (5,7,8),true,(5799/50000)⟩, ⟨areaIndex (7,8,9),false,(217369/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(82597/200000)⟩, ⟨areaIndex (4,5,8),true,(22169/200000)⟩, ⟨areaIndex (3,4,8),true,(67647/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[148, 10, 49, 25, 181, 60, 61],⟨areaIndex (2,8,9),true,(12643/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,1, false⟩,[6, 53, 175, 177, 77, 42],⟨areaIndex (0,1,7),true,(45319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[7, 54, 176, 178, 183, 62, 1],⟨areaIndex (2,7,9),true,(1546/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[21, 13, 70, 54, 37, 79, 206],⟨areaIndex (0,1,8),true,(310553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[22, 14, 71, 55, 102, 23],⟨areaIndex (2,3,8),false,(92063/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[150, 15, 167, 16, 200, 34, 6],⟨areaIndex (0,7,8),true,(127801/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 180],⟨areaIndex (0,1,4),true,(727651/1000000)⟩⟩, .regular ⟨.polynomial 1,[59, 44],⟨areaIndex (0,4,9),true,(698849/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[182, 15],⟨areaIndex (1,4,5),true,(71583/100000)⟩⟩, .regular ⟨.polynomial 80,[7, 204, 52],⟨areaIndex (0,1,3),true,(109653/250000)⟩⟩,
   .regular ⟨.polynomial 44,[50, 4, 176],⟨areaIndex (0,2,8),true,(41771/125000)⟩⟩, .regular ⟨.polynomial 44,[26, 5, 177],⟨areaIndex (0,2,7),false,(10079/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(10079/40000)⟩, ⟨areaIndex (0,2,8),true,(41771/125000)⟩, ⟨areaIndex (0,1,3),true,(109653/250000)⟩,
   ⟨areaIndex (1,4,5),true,(71583/100000)⟩, ⟨areaIndex (0,4,9),true,(698849/1000000)⟩, ⟨areaIndex (0,1,4),true,(727651/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(127801/1000000)⟩, ⟨areaIndex (2,3,8),false,(92063/200000)⟩, ⟨areaIndex (0,1,8),true,(310553/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1546/15625)⟩, ⟨areaIndex (0,1,7),true,(45319/200000)⟩, ⟨areaIndex (2,8,9),true,(12643/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[202, 6, 64],⟨areaIndex (0,4,7),true,(157021/500000)⟩⟩, .regular ⟨.polynomial 81,[7, 199, 50],⟨areaIndex (0,8,9),true,(319559/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 188, 180],⟨areaIndex (1,2,8),true,(165311/500000)⟩⟩, .regular ⟨.polynomial 49,[183, 181, 22],⟨areaIndex (2,5,8),true,(15099/50000)⟩⟩,
   .regular ⟨.polynomial 50,[27, 178, 26],⟨areaIndex (3,4,5),true,(339139/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 9, 10, 67, 171],⟨areaIndex (0,1,9),true,(22439/125000)⟩⟩,
   .regular ⟨.polynomial 82,[8, 206, 221, 64, 34],⟨areaIndex (0,3,5),true,(114473/1000000)⟩⟩, .regular ⟨.polynomial 83,[222, 5, 1, 207, 35],⟨areaIndex (0,5,9),true,(10101/100000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 194, 16, 196, 25],⟨areaIndex (0,1,7),true,(46553/200000)⟩⟩, .regular ⟨.polynomial 51,[12, 195, 197, 70, 26],⟨areaIndex (1,5,7),true,(11299/50000)⟩⟩,
   .regular ⟨.polynomial 12,[56, 82, 223, 203, 172],⟨areaIndex (0,2,9),true,(101483/1000000)⟩⟩, .regular ⟨.polynomial 52,[45, 83, 204, 193, 173],⟨areaIndex (2,5,9),true,(6813/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(6813/62500)⟩, ⟨areaIndex (0,2,9),true,(101483/1000000)⟩, ⟨areaIndex (1,5,7),true,(11299/50000)⟩,
   ⟨areaIndex (0,1,7),true,(46553/200000)⟩, ⟨areaIndex (0,5,9),true,(10101/100000)⟩, ⟨areaIndex (0,3,5),true,(114473/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(22439/125000)⟩, ⟨areaIndex (3,4,5),true,(339139/1000000)⟩, ⟨areaIndex (2,5,8),true,(15099/50000)⟩,
   ⟨areaIndex (1,2,8),true,(165311/500000)⟩, ⟨areaIndex (0,8,9),true,(319559/1000000)⟩, ⟨areaIndex (0,4,7),true,(157021/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 53,[78, 0, 195, 194, 43],⟨areaIndex (2,4,9),true,(116433/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 188, 72, 8, 169],⟨areaIndex (1,3,4),true,(22413/125000)⟩⟩,
   .regular ⟨.polynomial 58,[196, 189, 1, 9, 170],⟨areaIndex (2,3,4),true,(1231/10000)⟩⟩, .regular ⟨.polynomial 84,[230, 11, 215, 49, 40],⟨areaIndex (0,2,5),true,(98321/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[17, 53, 218, 13, 44],⟨areaIndex (2,4,8),true,(134997/500000)⟩⟩, .regular ⟨.polynomial 16,[75, 54, 219, 55, 45],⟨areaIndex (3,4,8),true,(869/6250)⟩⟩,
   .regular ⟨.polynomial 86,[220, 79, 218, 55, 46],⟨areaIndex (4,5,8),true,(115639/1000000)⟩⟩, .regular ⟨.polynomial 60,[221, 205, 25, 56, 47],⟨areaIndex (4,7,8),true,(96489/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 222, 16, 25, 17, 224, 186],⟨areaIndex (1,5,8),true,(30311/100000)⟩⟩, .regular ⟨.polynomial 63,[55, 25, 9, 26, 214, 225, 187],⟨areaIndex (1,5,9),true,(121201/500000)⟩⟩,
   .regular ⟨.polynomial 87,[54, 220, 205, 13, 215, 229, 22],⟨areaIndex (1,3,9),true,(41821/250000)⟩⟩, .regular ⟨.polynomial 64,[71, 221, 10, 14, 216, 22, 23],⟨areaIndex (1,4,9),true,(7229/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(7229/25000)⟩, ⟨areaIndex (1,3,9),true,(41821/250000)⟩, ⟨areaIndex (1,5,9),true,(121201/500000)⟩,
   ⟨areaIndex (1,5,8),true,(30311/100000)⟩, ⟨areaIndex (4,7,8),true,(96489/1000000)⟩, ⟨areaIndex (4,5,8),true,(115639/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(869/6250)⟩, ⟨areaIndex (2,4,8),true,(134997/500000)⟩, ⟨areaIndex (0,2,5),true,(98321/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(1231/10000)⟩, ⟨areaIndex (1,3,4),true,(22413/125000)⟩, ⟨areaIndex (2,4,9),true,(116433/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[17, 61, 198, 29, 224, 10, 184],⟨areaIndex (0,3,8),true,(4123/31250)⟩⟩, .regular ⟨.polynomial 20,[238, 211, 227, 39, 26, 213, 41],⟨areaIndex (0,1,7),true,(23733/100000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 16, 21, 40, 210, 214, 56],⟨areaIndex (1,3,7),true,(5249/40000)⟩⟩, .regular ⟨.polynomial 66,[209, 213, 8, 41, 23, 215, 43],⟨areaIndex (1,5,7),true,(237941/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[33, 208, 232, 42, 243, 79, 188],⟨areaIndex (0,2,7),true,(3671/31250)⟩⟩, .regular ⟨.polynomial 25,[34, 207, 66, 0, 231, 43, 57],⟨areaIndex (2,4,7),true,(247933/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[205, 9, 6, 204, 7, 11, 51],⟨areaIndex (1,3,4),true,(180213/1000000)⟩⟩, .regular ⟨.polynomial 68,[18, 37, 35, 209, 20, 11, 197],⟨areaIndex (7,8,9),true,(10171/100000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 218, 8, 210, 225, 12, 52],⟨areaIndex (1,2,4),true,(53703/250000)⟩⟩, .regular ⟨.polynomial 69,[18, 52, 28, 211, 217, 13, 63],⟨areaIndex (3,7,8),true,(97613/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[80, 2, 31, 232, 42, 43, 61],⟨areaIndex (1,7,9),true,(31491/200000)⟩⟩, .regular ⟨.polynomial 70,[43, 62, 32],⟨areaIndex (0,1,2),true,(168399/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(168399/1000000)⟩, ⟨areaIndex (1,7,9),true,(31491/200000)⟩, ⟨areaIndex (3,7,8),true,(97613/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(53703/250000)⟩, ⟨areaIndex (7,8,9),true,(10171/100000)⟩, ⟨areaIndex (1,3,4),true,(180213/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(247933/1000000)⟩, ⟨areaIndex (0,2,7),true,(3671/31250)⟩, ⟨areaIndex (1,5,7),true,(237941/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(5249/40000)⟩, ⟨areaIndex (0,1,7),true,(23733/100000)⟩, ⟨areaIndex (0,3,8),true,(4123/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[7, 243, 48],⟨areaIndex (0,2,3),true,(364087/1000000)⟩⟩, .regular ⟨.polynomial 71,[64, 12, 44],⟨areaIndex (0,2,3),false,(160231/200000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 44, 216],⟨areaIndex (0,2,8),true,(338273/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 241, 21],⟨areaIndex (0,3,4),true,(45497/125000)⟩⟩,
   .regular ⟨.polynomial 72,[242, 46, 20],⟨areaIndex (0,4,7),true,(31729/100000)⟩⟩, .regular ⟨.polynomial 73,[0, 204, 239],⟨areaIndex (4,7,9),false,(469847/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[39, 21, 66],⟨areaIndex (1,2,5),true,(198613/1000000)⟩⟩, .regular ⟨.polynomial 75,[16, 229, 9],⟨areaIndex (1,3,8),true,(160919/500000)⟩⟩,
   .regular ⟨.polynomial 76,[232, 230, 24],⟨areaIndex (1,4,8),true,(282489/1000000)⟩⟩, .regular ⟨.polynomial 38,[27, 219, 26],⟨areaIndex (3,4,5),true,(347679/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[27, 26, 65],⟨areaIndex (4,5,7),true,(82027/250000)⟩⟩, .support 78 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 62] ⟨areaIndex (0,1,9),true,(183997/1000000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(183997/1000000)⟩, ⟨areaIndex (4,5,7),true,(82027/250000)⟩, ⟨areaIndex (3,4,5),true,(347679/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(282489/1000000)⟩, ⟨areaIndex (1,3,8),true,(160919/500000)⟩, ⟨areaIndex (1,2,5),true,(198613/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(469847/1000000)⟩, ⟨areaIndex (0,4,7),true,(31729/100000)⟩, ⟨areaIndex (0,3,4),true,(45497/125000)⟩,
   ⟨areaIndex (0,2,8),true,(338273/1000000)⟩, ⟨areaIndex (0,2,3),false,(160231/200000)⟩, ⟨areaIndex (0,2,3),true,(364087/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 79,[12],⟨areaIndex (1,2,3),true,(168399/1000000)⟩⟩, .regular ⟨.polynomial 41,[3],⟨areaIndex (2,3,5),false,(652321/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[35],⟨areaIndex (2,4,5),false,(8769/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[220, 239, 10, 25, 14, 2, 36],⟨areaIndex (2,3,7),true,(83663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[221, 7, 254, 60, 221],⟨areaIndex (0,1,8),false,(456247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[222, 8, 255, 61, 17, 219],⟨areaIndex (0,2,8),false,(232379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[223, 9, 256, 62, 6, 217],⟨areaIndex (0,8,9),false,(28889/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[224, 10, 257, 63, 39, 12, 4],⟨areaIndex (2,5,8),false,(425421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[225, 11, 258, 64, 16, 25],⟨areaIndex (3,4,8),true,(14377/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[226, 12, 259, 65, 49, 35, 213],⟨areaIndex (5,8,9),false,(50269/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[227, 13, 260, 66, 256, 23, 16],⟨areaIndex (7,8,9),false,(104271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[21, 7, 266, 30, 259, 55, 233],⟨areaIndex (5,7,8),true,(58629/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(58629/500000)⟩, ⟨areaIndex (7,8,9),false,(104271/500000)⟩, ⟨areaIndex (5,8,9),false,(50269/125000)⟩,
   ⟨areaIndex (3,4,8),true,(14377/100000)⟩, ⟨areaIndex (2,5,8),false,(425421/1000000)⟩, ⟨areaIndex (0,8,9),false,(28889/62500)⟩,
   ⟨areaIndex (0,2,8),false,(232379/500000)⟩, ⟨areaIndex (0,1,8),false,(456247/1000000)⟩, ⟨areaIndex (2,3,7),true,(83663/500000)⟩,
   ⟨areaIndex (2,4,5),false,(8769/10000)⟩, ⟨areaIndex (2,3,5),false,(652321/1000000)⟩, ⟨areaIndex (1,2,3),true,(168399/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[226, 43, 262, 21, 230, 11, 221],⟨areaIndex (1,3,8),false,(721797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[227, 44, 263, 22, 230, 28],⟨areaIndex (1,4,8),false,(80437/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,4, true⟩,[228, 45, 264, 23, 228],⟨areaIndex (2,4,8),false,(7036/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 31, 261, 69, 27, 60, 256],⟨areaIndex (1,2,7),true,(787/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 30, 250, 37, 279, 57, 264],⟨areaIndex (0,5,7),true,(47883/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[225, 18, 37, 253, 16, 50, 249],⟨areaIndex (2,3,7),true,(85427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[226, 47, 45, 21, 17, 51, 250],⟨areaIndex (2,3,8),true,(111443/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[227, 48, 46, 22, 260, 54, 55],⟨areaIndex (2,8,9),true,(53093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,0,1, false⟩,[6, 48, 254, 256, 73, 76],⟨areaIndex (0,1,7),true,(240071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[7, 49, 255, 257, 262, 56, 1],⟨areaIndex (2,7,9),true,(101467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[19, 51, 66, 53, 34, 75, 285],⟨areaIndex (0,1,8),true,(321499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[20, 52, 67, 54, 181, 21],⟨areaIndex (2,3,8),false,(89407/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(89407/200000)⟩, ⟨areaIndex (0,1,8),true,(321499/1000000)⟩, ⟨areaIndex (2,7,9),true,(101467/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(240071/1000000)⟩, ⟨areaIndex (2,8,9),true,(53093/500000)⟩, ⟨areaIndex (2,3,8),true,(111443/500000)⟩,
   ⟨areaIndex (2,3,7),true,(85427/500000)⟩, ⟨areaIndex (0,5,7),true,(47883/500000)⟩, ⟨areaIndex (1,2,7),true,(787/5000)⟩,
   ⟨areaIndex (2,4,8),false,(7036/15625)⟩, ⟨areaIndex (1,4,8),false,(80437/200000)⟩, ⟨areaIndex (1,3,8),false,(721797/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[229, 53, 246, 15, 279, 31, 7],⟨areaIndex (0,7,8),true,(32349/250000)⟩⟩, .regular ⟨.polynomial 0,[0, 259],⟨areaIndex (0,1,4),true,(364623/500000)⟩⟩,
   .regular ⟨.polynomial 1,[54, 42],⟨areaIndex (0,4,9),true,(705049/1000000)⟩⟩, .regular ⟨.polynomial 43,[261, 15],⟨areaIndex (1,4,5),true,(179277/250000)⟩⟩,
   .regular ⟨.polynomial 91,[254, 56],⟨areaIndex (2,4,5),true,(696339/1000000)⟩⟩, .regular ⟨.polynomial 80,[8, 284, 50],⟨areaIndex (0,1,3),true,(58037/125000)⟩⟩,
   .regular ⟨.polynomial 3,[39, 280, 61],⟨areaIndex (0,2,4),true,(701267/1000000)⟩⟩, .regular ⟨.polynomial 44,[50, 6, 257],⟨areaIndex (0,2,8),true,(84967/250000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 7, 258],⟨areaIndex (0,2,7),false,(121181/500000)⟩⟩, .regular ⟨.polynomial 47,[283, 8, 61],⟨areaIndex (0,4,7),true,(63777/200000)⟩⟩,
   .regular ⟨.polynomial 81,[9, 280, 50],⟨areaIndex (0,8,9),true,(162053/500000)⟩⟩, .regular ⟨.polynomial 48,[19, 269, 261],⟨areaIndex (1,2,8),true,(1717/5000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(1717/5000)⟩, ⟨areaIndex (0,8,9),true,(162053/500000)⟩, ⟨areaIndex (0,4,7),true,(63777/200000)⟩,
   ⟨areaIndex (0,2,7),false,(121181/500000)⟩, ⟨areaIndex (0,2,8),true,(84967/250000)⟩, ⟨areaIndex (0,2,4),true,(701267/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(58037/125000)⟩, ⟨areaIndex (2,4,5),true,(696339/1000000)⟩, ⟨areaIndex (1,4,5),true,(179277/250000)⟩,
   ⟨areaIndex (0,4,9),true,(705049/1000000)⟩, ⟨areaIndex (0,1,4),true,(364623/500000)⟩, ⟨areaIndex (0,7,8),true,(32349/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 49,[264, 262, 24],⟨areaIndex (2,5,8),true,(151629/500000)⟩⟩, .regular ⟨.polynomial 50,[28, 259, 66],⟨areaIndex (3,4,5),true,(352409/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[50, 11, 12, 75, 252],⟨areaIndex (0,1,9),true,(1749/8000)⟩⟩, .regular ⟨.polynomial 92,[51, 287, 302, 7, 34],⟨areaIndex (0,2,5),true,(103603/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[10, 288, 303, 63, 35],⟨areaIndex (0,3,5),true,(60767/500000)⟩⟩, .regular ⟨.polynomial 83,[304, 6, 2, 289, 36],⟨areaIndex (0,5,9),true,(27657/250000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 276, 19, 278, 28],⟨areaIndex (0,1,7),true,(24297/100000)⟩⟩, .regular ⟨.polynomial 12,[55, 78, 12, 284, 253],⟨areaIndex (0,2,9),true,(109327/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[43, 15, 49, 77, 42],⟨areaIndex (1,2,4),true,(108621/500000)⟩⟩, .regular ⟨.polynomial 52,[50, 80, 286, 16, 255],⟨areaIndex (2,5,9),true,(11327/100000)⟩⟩,
   .regular ⟨.polynomial 53,[79, 0, 277, 17, 44],⟨areaIndex (2,4,9),true,(2413/20000)⟩⟩, .regular ⟨.polynomial 57,[19, 270, 71, 9, 251],⟨areaIndex (1,3,4),true,(99751/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(99751/500000)⟩, ⟨areaIndex (2,4,9),true,(2413/20000)⟩, ⟨areaIndex (2,5,9),true,(11327/100000)⟩,
   ⟨areaIndex (1,2,4),true,(108621/500000)⟩, ⟨areaIndex (0,2,9),true,(109327/1000000)⟩, ⟨areaIndex (0,1,7),true,(24297/100000)⟩,
   ⟨areaIndex (0,5,9),true,(27657/250000)⟩, ⟨areaIndex (0,3,5),true,(60767/500000)⟩, ⟨areaIndex (0,2,5),true,(103603/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(1749/8000)⟩, ⟨areaIndex (3,4,5),true,(352409/1000000)⟩, ⟨areaIndex (2,5,8),true,(151629/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 58,[19, 271, 1, 10, 252],⟨areaIndex (2,3,4),true,(25389/200000)⟩⟩, .regular ⟨.polynomial 85,[17, 52, 299, 13, 44],⟨areaIndex (2,4,8),true,(280429/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 53, 300, 54, 45],⟨areaIndex (3,4,8),true,(147291/1000000)⟩⟩, .regular ⟨.polynomial 86,[301, 78, 299, 54, 46],⟨areaIndex (4,5,8),true,(59683/500000)⟩⟩,
   .regular ⟨.polynomial 60,[302, 286, 27, 55, 47],⟨areaIndex (4,7,8),true,(99073/1000000)⟩⟩, .regular ⟨.polynomial 18,[58, 303, 16, 27, 17, 305, 267],⟨areaIndex (1,5,8),true,(61607/200000)⟩⟩,
   .regular ⟨.polynomial 63,[59, 27, 8, 28, 295, 306, 268],⟨areaIndex (1,5,9),true,(5247/20000)⟩⟩, .regular ⟨.polynomial 87,[54, 301, 286, 12, 296, 310, 22],⟨areaIndex (1,3,9),true,(96769/500000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 302, 9, 13, 297, 22, 23],⟨areaIndex (1,4,9),true,(326677/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 60, 279, 31, 305, 9, 265],⟨areaIndex (0,3,8),true,(3423/25000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 292, 308, 42, 26, 294, 43],⟨areaIndex (0,1,7),true,(24753/100000)⟩⟩, .regular ⟨.polynomial 65,[10, 79, 21, 43, 291, 295, 56],⟨areaIndex (1,3,7),true,(141817/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(141817/1000000)⟩, ⟨areaIndex (0,1,7),true,(24753/100000)⟩, ⟨areaIndex (0,3,8),true,(3423/25000)⟩,
   ⟨areaIndex (1,4,9),true,(326677/1000000)⟩, ⟨areaIndex (1,3,9),true,(96769/500000)⟩, ⟨areaIndex (1,5,9),true,(5247/20000)⟩,
   ⟨areaIndex (1,5,8),true,(61607/200000)⟩, ⟨areaIndex (4,7,8),true,(99073/1000000)⟩, ⟨areaIndex (4,5,8),true,(59683/500000)⟩,
   ⟨areaIndex (3,4,8),true,(147291/1000000)⟩, ⟨areaIndex (2,4,8),true,(280429/1000000)⟩, ⟨areaIndex (2,3,4),true,(25389/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 66,[31, 294, 8, 44, 23, 296, 45],⟨areaIndex (1,5,7),true,(248167/1000000)⟩⟩, .regular ⟨.polynomial 67,[35, 289, 313, 45, 324, 79, 269],⟨areaIndex (0,2,7),true,(119689/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 288, 65, 0, 312, 46, 57],⟨areaIndex (2,4,7),true,(254837/1000000)⟩⟩, .regular ⟨.polynomial 94,[22, 289, 46, 44, 318, 26, 57],⟨areaIndex (3,5,7),true,(130929/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[287, 10, 7, 286, 8, 12, 54],⟨areaIndex (1,3,4),true,(102113/500000)⟩⟩, .regular ⟨.polynomial 68,[18, 40, 38, 291, 21, 12, 279],⟨areaIndex (7,8,9),true,(26093/250000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 300, 9, 292, 307, 13, 55],⟨areaIndex (1,2,4),true,(60917/250000)⟩⟩, .regular ⟨.polynomial 69,[18, 55, 29, 293, 299, 14, 64],⟨areaIndex (3,7,8),true,(20269/200000)⟩⟩,
   .regular ⟨.polynomial 89,[80, 2, 32, 314, 45, 46, 62],⟨areaIndex (1,7,9),true,(176723/1000000)⟩⟩, .regular ⟨.polynomial 70,[46, 63, 33],⟨areaIndex (0,1,2),true,(200141/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 325, 52],⟨areaIndex (0,2,3),true,(383543/1000000)⟩⟩, .regular ⟨.polynomial 71,[65, 13, 47],⟨areaIndex (0,2,3),false,(774873/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(774873/1000000)⟩, ⟨areaIndex (0,2,3),true,(383543/1000000)⟩, ⟨areaIndex (0,1,2),true,(200141/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(176723/1000000)⟩, ⟨areaIndex (3,7,8),true,(20269/200000)⟩, ⟨areaIndex (1,2,4),true,(60917/250000)⟩,
   ⟨areaIndex (7,8,9),true,(26093/250000)⟩, ⟨areaIndex (1,3,4),true,(102113/500000)⟩, ⟨areaIndex (3,5,7),true,(130929/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(254837/1000000)⟩, ⟨areaIndex (0,2,7),true,(119689/1000000)⟩, ⟨areaIndex (1,5,7),true,(248167/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[10, 47, 298],⟨areaIndex (0,2,8),true,(68417/200000)⟩⟩, .regular ⟨.polynomial 34,[15, 323, 22],⟨areaIndex (0,3,4),true,(377211/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[324, 49, 21],⟨areaIndex (0,4,7),true,(321469/1000000)⟩⟩, .regular ⟨.polynomial 73,[0, 286, 321],⟨areaIndex (4,7,9),false,(116417/250000)⟩⟩,
   .regular ⟨.polynomial 90,[40, 22, 68],⟨areaIndex (1,2,5),true,(113007/500000)⟩⟩, .regular ⟨.polynomial 95,[17, 16, 13],⟨areaIndex (1,3,5),true,(520913/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[18, 312, 10],⟨areaIndex (1,3,8),true,(168081/500000)⟩⟩, .regular ⟨.polynomial 76,[315, 313, 26],⟨areaIndex (1,4,8),true,(285073/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[314, 11, 14],⟨areaIndex (1,8,9),true,(74819/200000)⟩⟩, .regular ⟨.polynomial 37,[31, 44, 29],⟨areaIndex (2,4,5),true,(703053/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[31, 304, 30],⟨areaIndex (3,4,5),true,(359657/1000000)⟩⟩, .regular ⟨.polynomial 77,[31, 30, 71],⟨areaIndex (4,5,7),true,(335697/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(335697/1000000)⟩, ⟨areaIndex (3,4,5),true,(359657/1000000)⟩, ⟨areaIndex (2,4,5),true,(703053/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(74819/200000)⟩, ⟨areaIndex (1,4,8),true,(285073/1000000)⟩, ⟨areaIndex (1,3,8),true,(168081/500000)⟩,
   ⟨areaIndex (1,3,5),true,(520913/1000000)⟩, ⟨areaIndex (1,2,5),true,(113007/500000)⟩, ⟨areaIndex (4,7,9),false,(116417/250000)⟩,
   ⟨areaIndex (0,4,7),true,(321469/1000000)⟩, ⟨areaIndex (0,3,4),true,(377211/1000000)⟩, ⟨areaIndex (0,2,8),true,(68417/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 79,[14],⟨areaIndex (1,2,3),true,(200141/1000000)⟩⟩, .regular ⟨.polynomial 41,[2],⟨areaIndex (2,3,5),false,(640343/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[37],⟨areaIndex (2,4,5),false,(174611/200000)⟩⟩, .regular ⟨.polynomial 42,[5],⟨areaIndex (2,3,4),false,(296947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[305, 324, 13, 29, 17, 3, 39],⟨areaIndex (2,3,7),true,(91963/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[306, 9, 339, 66, 306],⟨areaIndex (0,1,8),false,(453663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[307, 10, 340, 67, 20, 304],⟨areaIndex (0,2,8),false,(45847/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[308, 11, 341, 68, 52, 302],⟨areaIndex (0,8,9),false,(227809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[309, 12, 342, 69, 355, 300],⟨areaIndex (1,5,8),false,(448973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[310, 13, 343, 70, 53, 16, 6],⟨areaIndex (2,5,8),false,(415419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[311, 14, 344, 71, 50, 335, 47],⟨areaIndex (2,8,9),true,(109283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[312, 15, 345, 72, 21, 30],⟨areaIndex (3,4,8),true,(76061/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(76061/500000)⟩, ⟨areaIndex (2,8,9),true,(109283/1000000)⟩, ⟨areaIndex (2,5,8),false,(415419/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(448973/1000000)⟩, ⟨areaIndex (0,8,9),false,(227809/500000)⟩, ⟨areaIndex (0,2,8),false,(45847/100000)⟩,
   ⟨areaIndex (0,1,8),false,(453663/1000000)⟩, ⟨areaIndex (2,3,7),true,(91963/500000)⟩, ⟨areaIndex (2,3,4),false,(296947/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(174611/200000)⟩, ⟨areaIndex (2,3,5),false,(640343/1000000)⟩, ⟨areaIndex (1,2,3),true,(200141/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[313, 16, 346, 73, 54, 41, 300],⟨areaIndex (5,8,9),false,(196843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[314, 17, 347, 74, 343, 28, 21],⟨areaIndex (7,8,9),false,(202359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[26, 9, 353, 36, 346, 61, 320],⟨areaIndex (5,7,8),true,(23647/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, true⟩,[313, 36, 24, 37, 318, 309],⟨areaIndex (1,2,7),false,(91323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[314, 50, 350, 27, 318, 15, 309],⟨areaIndex (1,3,8),false,(44871/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[315, 51, 351, 28, 318, 34],⟨areaIndex (1,4,8),false,(49443/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,4, true⟩,[316, 52, 352, 29, 316],⟨areaIndex (2,4,8),false,(111623/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[11, 37, 349, 78, 33, 67, 344],⟨areaIndex (1,2,7),true,(84327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 36, 338, 44, 367, 63, 352],⟨areaIndex (0,5,7),true,(12087/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[313, 21, 44, 341, 20, 56, 337],⟨areaIndex (2,3,7),true,(92653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[314, 54, 52, 26, 21, 57, 338],⟨areaIndex (2,3,8),true,(46063/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[5, 54, 341, 343, 348, 60, 12],⟨areaIndex (2,7,9),true,(103329/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(103329/1000000)⟩, ⟨areaIndex (2,3,8),true,(46063/200000)⟩, ⟨areaIndex (2,3,7),true,(92653/500000)⟩,
   ⟨areaIndex (0,5,7),true,(12087/125000)⟩, ⟨areaIndex (1,2,7),true,(84327/500000)⟩, ⟨areaIndex (2,4,8),false,(111623/250000)⟩,
   ⟨areaIndex (1,4,8),false,(49443/125000)⟩, ⟨areaIndex (1,3,8),false,(44871/62500)⟩, ⟨areaIndex (1,2,7),false,(91323/200000)⟩,
   ⟨areaIndex (5,7,8),true,(23647/200000)⟩, ⟨areaIndex (7,8,9),false,(202359/1000000)⟩, ⟨areaIndex (5,8,9),false,(196843/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[21, 24, 336, 45, 20, 22],⟨areaIndex (2,3,7),false,(357547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[22, 57, 72, 59, 39, 83, 372],⟨areaIndex (0,1,8),true,(6573/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[23, 58, 73, 60, 22, 24],⟨areaIndex (2,3,8),false,(86703/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[316, 59, 333, 15, 366, 36, 6],⟨areaIndex (0,7,8),true,(130343/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 346],⟨areaIndex (0,1,4),true,(730193/1000000)⟩⟩, .regular ⟨.polynomial 1,[60, 47],⟨areaIndex (0,4,9),true,(142059/200000)⟩⟩,
   .regular ⟨.polynomial 97,[52, 369, 8],⟨areaIndex (0,2,3),true,(79599/200000)⟩⟩, .regular ⟨.polynomial 3,[42, 365, 65],⟨areaIndex (0,2,4),true,(357757/500000)⟩⟩,
   .regular ⟨.polynomial 44,[54, 4, 342],⟨areaIndex (0,2,8),true,(42879/125000)⟩⟩, .regular ⟨.polynomial 44,[26, 5, 343],⟨areaIndex (0,2,7),false,(235127/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[60, 368, 22],⟨areaIndex (0,3,4),true,(191021/500000)⟩⟩, .regular ⟨.polynomial 47,[369, 7, 66],⟨areaIndex (0,4,7),true,(20151/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(20151/62500)⟩, ⟨areaIndex (0,3,4),true,(191021/500000)⟩, ⟨areaIndex (0,2,7),false,(235127/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(42879/125000)⟩, ⟨areaIndex (0,2,4),true,(357757/500000)⟩, ⟨areaIndex (0,2,3),true,(79599/200000)⟩,
   ⟨areaIndex (0,4,9),true,(142059/200000)⟩, ⟨areaIndex (0,1,4),true,(730193/1000000)⟩, ⟨areaIndex (0,7,8),true,(130343/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(86703/200000)⟩, ⟨areaIndex (0,1,8),true,(6573/20000)⟩, ⟨areaIndex (2,3,7),false,(357547/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 4,[331, 0, 366],⟨areaIndex (4,7,9),false,(464721/1000000)⟩⟩, .regular ⟨.polynomial 81,[9, 367, 55],⟨areaIndex (0,8,9),true,(65543/200000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 356, 348],⟨areaIndex (1,2,8),true,(177327/500000)⟩⟩, .regular ⟨.polynomial 49,[351, 349, 24],⟨areaIndex (2,5,8),true,(60847/200000)⟩⟩,
   .regular ⟨.polynomial 50,[28, 346, 72],⟨areaIndex (3,4,5),true,(45561/125000)⟩⟩, .regular ⟨.polynomial 7,[55, 11, 12, 81, 339],⟨areaIndex (0,1,9),true,(7869/31250)⟩⟩,
   .regular ⟨.polynomial 92,[56, 374, 389, 9, 36],⟨areaIndex (0,2,5),true,(111349/1000000)⟩⟩, .regular ⟨.polynomial 83,[390, 5, 1, 375, 37],⟨areaIndex (0,5,9),true,(118801/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 362, 18, 364, 26],⟨areaIndex (0,1,7),true,(124477/500000)⟩⟩, .regular ⟨.polynomial 12,[59, 82, 13, 370, 339],⟨areaIndex (0,2,9),true,(58443/500000)⟩⟩,
   .regular ⟨.polynomial 93,[45, 48, 53, 81, 44],⟨areaIndex (1,2,4),true,(264547/1000000)⟩⟩, .regular ⟨.polynomial 52,[54, 84, 372, 49, 341],⟨areaIndex (2,5,9),true,(23883/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(23883/200000)⟩, ⟨areaIndex (1,2,4),true,(264547/1000000)⟩, ⟨areaIndex (0,2,9),true,(58443/500000)⟩,
   ⟨areaIndex (0,1,7),true,(124477/500000)⟩, ⟨areaIndex (0,5,9),true,(118801/1000000)⟩, ⟨areaIndex (0,2,5),true,(111349/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(7869/31250)⟩, ⟨areaIndex (3,4,5),true,(45561/125000)⟩, ⟨areaIndex (2,5,8),true,(60847/200000)⟩,
   ⟨areaIndex (1,2,8),true,(177327/500000)⟩, ⟨areaIndex (0,8,9),true,(65543/200000)⟩, ⟨areaIndex (4,7,9),false,(464721/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 53,[83, 0, 363, 50, 46],⟨areaIndex (2,4,9),true,(125781/1000000)⟩⟩, .regular ⟨.polynomial 54,[20, 84, 14, 2, 347],⟨areaIndex (1,3,4),true,(21979/100000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 54, 384, 0, 351],⟨areaIndex (3,4,8),true,(77759/500000)⟩⟩, .regular ⟨.polynomial 58,[53, 358, 2, 10, 339],⟨areaIndex (2,3,4),true,(131621/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[399, 358, 384, 58, 43],⟨areaIndex (0,3,5),true,(25433/200000)⟩⟩, .regular ⟨.polynomial 99,[17, 29, 383, 74, 16],⟨areaIndex (0,2,7),true,(61343/500000)⟩⟩,
   .regular ⟨.polynomial 100,[28, 360, 386, 59, 45],⟨areaIndex (0,3,8),true,(34427/250000)⟩⟩, .regular ⟨.polynomial 86,[389, 85, 387, 59, 49],⟨areaIndex (4,5,8),true,(24317/200000)⟩⟩,
   .regular ⟨.polynomial 60,[390, 374, 28, 60, 50],⟨areaIndex (4,7,8),true,(100969/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 1, 61, 17, 48],⟨areaIndex (2,4,8),true,(57843/200000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 392, 18, 29, 19, 394, 356],⟨areaIndex (1,5,8),true,(9789/31250)⟩⟩, .regular ⟨.polynomial 87,[58, 389, 374, 14, 384, 398, 25],⟨areaIndex (1,3,9),true,(42883/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(42883/200000)⟩, ⟨areaIndex (1,5,8),true,(9789/31250)⟩, ⟨areaIndex (2,4,8),true,(57843/200000)⟩,
   ⟨areaIndex (4,7,8),true,(100969/1000000)⟩, ⟨areaIndex (4,5,8),true,(24317/200000)⟩, ⟨areaIndex (0,3,8),true,(34427/250000)⟩,
   ⟨areaIndex (0,2,7),true,(61343/500000)⟩, ⟨areaIndex (0,3,5),true,(25433/200000)⟩, ⟨areaIndex (2,3,4),true,(131621/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(77759/500000)⟩, ⟨areaIndex (1,3,4),true,(21979/100000)⟩, ⟨areaIndex (2,4,9),true,(125781/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 64,[13, 390, 11, 15, 385, 24, 26],⟨areaIndex (1,4,9),true,(365339/1000000)⟩⟩, .regular ⟨.polynomial 101,[368, 35, 0, 6, 1, 395, 53],⟨areaIndex (1,3,4),true,(221271/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 66, 368, 33, 394, 0, 354],⟨areaIndex (0,3,8),true,(141493/1000000)⟩⟩, .regular ⟨.polynomial 102,[32, 383, 11, 18, 28, 43, 361],⟨areaIndex (1,3,7),true,(152243/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[32, 382, 398, 44, 31, 384, 45],⟨areaIndex (0,1,7),true,(255613/1000000)⟩⟩, .regular ⟨.polynomial 66,[67, 383, 9, 45, 25, 385, 46],⟨areaIndex (1,5,7),true,(127867/500000)⟩⟩,
   .regular ⟨.polynomial 25,[37, 376, 70, 12, 400, 46, 60],⟨areaIndex (2,4,7),true,(52271/200000)⟩⟩, .regular ⟨.polynomial 94,[14, 377, 46, 44, 406, 27, 60],⟨areaIndex (3,5,7),true,(34021/250000)⟩⟩,
   .regular ⟨.polynomial 88,[375, 9, 7, 374, 8, 12, 55],⟨areaIndex (1,3,4),true,(226521/1000000)⟩⟩, .regular ⟨.polynomial 103,[38, 12, 17, 41, 34, 379, 367],⟨areaIndex (3,7,8),true,(52673/500000)⟩⟩,
   .regular ⟨.polynomial 68,[21, 42, 40, 380, 24, 13, 368],⟨areaIndex (7,8,9),true,(21383/200000)⟩⟩, .regular ⟨.polynomial 29,[22, 389, 10, 381, 396, 14, 57],⟨areaIndex (1,2,4),true,(272111/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(272111/1000000)⟩, ⟨areaIndex (7,8,9),true,(21383/200000)⟩, ⟨areaIndex (3,7,8),true,(52673/500000)⟩,
   ⟨areaIndex (1,3,4),true,(226521/1000000)⟩, ⟨areaIndex (3,5,7),true,(34021/250000)⟩, ⟨areaIndex (2,4,7),true,(52271/200000)⟩,
   ⟨areaIndex (1,5,7),true,(127867/500000)⟩, ⟨areaIndex (0,1,7),true,(255613/1000000)⟩, ⟨areaIndex (1,3,7),true,(152243/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(141493/1000000)⟩, ⟨areaIndex (1,3,4),true,(221271/1000000)⟩, ⟨areaIndex (1,4,9),true,(365339/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 89,[86, 1, 33, 402, 46, 48, 65],⟨areaIndex (1,7,9),true,(48171/250000)⟩⟩, .regular ⟨.polynomial 70,[47, 66, 34],⟨areaIndex (0,1,2),true,(112417/500000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 413, 52],⟨areaIndex (0,2,3),true,(12531/31250)⟩⟩, .regular ⟨.polynomial 71,[68, 12, 48],⟨areaIndex (0,2,3),false,(187623/250000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 48, 386],⟨areaIndex (0,2,8),true,(346029/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 411, 26],⟨areaIndex (0,3,4),true,(390011/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[412, 50, 21],⟨areaIndex (0,4,7),true,(40539/125000)⟩⟩, .regular ⟨.polynomial 90,[40, 20, 69],⟨areaIndex (1,2,5),true,(252483/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[16, 14, 12],⟨areaIndex (1,3,5),true,(544061/1000000)⟩⟩, .regular ⟨.polynomial 76,[401, 399, 24],⟨areaIndex (1,4,8),true,(286969/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[23, 85, 69],⟨areaIndex (1,5,9),true,(293657/1000000)⟩⟩, .regular ⟨.polynomial 96,[401, 10, 12],⟨areaIndex (1,8,9),true,(392599/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(392599/1000000)⟩, ⟨areaIndex (1,5,9),true,(293657/1000000)⟩, ⟨areaIndex (1,4,8),true,(286969/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(544061/1000000)⟩, ⟨areaIndex (1,2,5),true,(252483/1000000)⟩, ⟨areaIndex (0,4,7),true,(40539/125000)⟩,
   ⟨areaIndex (0,3,4),true,(390011/1000000)⟩, ⟨areaIndex (0,2,8),true,(346029/1000000)⟩, ⟨areaIndex (0,2,3),false,(187623/250000)⟩,
   ⟨areaIndex (0,2,3),true,(12531/31250)⟩, ⟨areaIndex (0,1,2),true,(112417/500000)⟩, ⟨areaIndex (1,7,9),true,(48171/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 37,[26, 44, 28],⟨areaIndex (2,4,5),true,(143007/200000)⟩⟩, .regular ⟨.polynomial 38,[34, 391, 29],⟨areaIndex (3,4,5),true,(370103/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[30, 29, 71],⟨areaIndex (4,5,7),true,(340789/1000000)⟩⟩, .support 105 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1023/1000)⟩ [62, 71] ⟨areaIndex (1,2,3),false,(645799/1000000)⟩,
   .regular ⟨.polynomial 79,[14],⟨areaIndex (1,2,3),true,(112417/500000)⟩⟩, .regular ⟨.polynomial 79,[1],⟨areaIndex (0,1,2),false,(645799/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,5),false,(629897/1000000)⟩⟩, .regular ⟨.polynomial 42,[39],⟨areaIndex (2,4,5),false,(868379/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (2,3,4),false,(56993/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[394, 413, 14, 28, 18, 4, 41],⟨areaIndex (2,3,7),true,(99043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[395, 12, 428, 68, 395],⟨areaIndex (0,1,8),false,(451767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[396, 13, 429, 69, 21, 393],⟨areaIndex (0,2,8),false,(453699/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(453699/1000000)⟩, ⟨areaIndex (0,1,8),false,(451767/1000000)⟩, ⟨areaIndex (2,3,7),true,(99043/500000)⟩,
   ⟨areaIndex (2,3,4),false,(56993/200000)⟩, ⟨areaIndex (2,4,5),false,(868379/1000000)⟩, ⟨areaIndex (2,3,5),false,(629897/1000000)⟩,
   ⟨areaIndex (0,1,2),false,(645799/1000000)⟩, ⟨areaIndex (1,2,3),true,(112417/500000)⟩, ⟨areaIndex (1,2,3),false,(645799/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(340789/1000000)⟩, ⟨areaIndex (3,4,5),true,(370103/1000000)⟩, ⟨areaIndex (2,4,5),true,(143007/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[397, 14, 430, 70, 54, 391],⟨areaIndex (0,8,9),false,(449901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[398, 15, 431, 71, 444, 389],⟨areaIndex (1,5,8),false,(13961/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[399, 16, 432, 72, 55, 18, 6],⟨areaIndex (2,5,8),false,(405021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[400, 17, 433, 73, 53, 424, 50],⟨areaIndex (2,8,9),true,(57097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[401, 18, 434, 74, 22, 31],⟨areaIndex (3,4,8),true,(159891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[402, 19, 435, 75, 57, 18, 389],⟨areaIndex (5,8,9),false,(385187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[26, 8, 441, 48, 434, 62, 408],⟨areaIndex (5,7,8),true,(4767/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, true⟩,[401, 36, 24, 49, 13, 397],⟨areaIndex (1,2,7),false,(28243/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[402, 46, 438, 27, 406, 15, 397],⟨areaIndex (1,3,8),false,(357401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[403, 47, 439, 28, 406, 33],⟨areaIndex (1,4,8),false,(388823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,4, true⟩,[404, 48, 440, 29, 404],⟨areaIndex (2,4,8),false,(110637/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 36, 437, 79, 33, 68, 432],⟨areaIndex (1,2,7),true,(11151/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11151/62500)⟩, ⟨areaIndex (2,4,8),false,(110637/250000)⟩, ⟨areaIndex (1,4,8),false,(388823/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(357401/500000)⟩, ⟨areaIndex (1,2,7),false,(28243/62500)⟩, ⟨areaIndex (5,7,8),true,(4767/40000)⟩,
   ⟨areaIndex (5,8,9),false,(385187/1000000)⟩, ⟨areaIndex (3,4,8),true,(159891/1000000)⟩, ⟨areaIndex (2,8,9),true,(57097/500000)⟩,
   ⟨areaIndex (2,5,8),false,(405021/1000000)⟩, ⟨areaIndex (1,5,8),false,(13961/31250)⟩, ⟨areaIndex (0,8,9),false,(449901/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 38, 426, 44, 455, 55, 440],⟨areaIndex (0,5,7),true,(19489/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[401, 53, 50, 27, 20, 57, 425],⟨areaIndex (2,3,8),true,(47407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[4, 53, 428, 430, 435, 61, 10],⟨areaIndex (2,7,9),true,(105909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[19, 24, 423, 44, 18, 20],⟨areaIndex (2,3,7),false,(172879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[20, 56, 72, 54, 38, 83, 459],⟨areaIndex (0,1,8),true,(334697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[21, 57, 73, 55, 20, 22],⟨areaIndex (2,3,8),false,(420857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[403, 58, 420, 13, 453, 35, 5],⟨areaIndex (0,7,8),true,(2621/20000)⟩⟩, .regular ⟨.polynomial 0,[0, 433],⟨areaIndex (0,1,4),true,(7309/10000)⟩⟩,
   .regular ⟨.polynomial 1,[59, 45],⟨areaIndex (0,4,9),true,(357367/500000)⟩⟩, .regular ⟨.polynomial 97,[63, 456, 23],⟨areaIndex (0,2,3),true,(103443/250000)⟩⟩,
   .regular ⟨.polynomial 3,[41, 452, 60],⟨areaIndex (0,2,4),true,(182061/250000)⟩⟩, .regular ⟨.polynomial 44,[65, 4, 429],⟨areaIndex (0,2,8),true,(21671/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(21671/62500)⟩, ⟨areaIndex (0,2,4),true,(182061/250000)⟩, ⟨areaIndex (0,2,3),true,(103443/250000)⟩,
   ⟨areaIndex (0,4,9),true,(357367/500000)⟩, ⟨areaIndex (0,1,4),true,(7309/10000)⟩, ⟨areaIndex (0,7,8),true,(2621/20000)⟩,
   ⟨areaIndex (2,3,8),false,(420857/1000000)⟩, ⟨areaIndex (0,1,8),true,(334697/1000000)⟩, ⟨areaIndex (2,3,7),false,(172879/500000)⟩,
   ⟨areaIndex (2,7,9),true,(105909/1000000)⟩, ⟨areaIndex (2,3,8),true,(47407/200000)⟩, ⟨areaIndex (0,5,7),true,(19489/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 44,[24, 5, 430],⟨areaIndex (0,2,7),false,(229649/1000000)⟩⟩, .regular ⟨.polynomial 45,[58, 455, 20],⟨areaIndex (0,3,4),true,(24649/62500)⟩⟩,
   .regular ⟨.polynomial 47,[456, 7, 65],⟨areaIndex (0,4,7),true,(325019/1000000)⟩⟩, .regular ⟨.polynomial 4,[418, 0, 453],⟨areaIndex (4,7,9),false,(231059/500000)⟩⟩,
   .regular ⟨.polynomial 81,[9, 454, 53],⟨areaIndex (0,8,9),true,(66193/200000)⟩⟩, .regular ⟨.polynomial 48,[17, 443, 435],⟨areaIndex (1,2,8),true,(5694/15625)⟩⟩,
   .regular ⟨.polynomial 49,[438, 436, 23],⟨areaIndex (2,5,8),true,(12207/40000)⟩⟩, .regular ⟨.polynomial 50,[26, 433, 71],⟨areaIndex (3,4,5),true,(93619/250000)⟩⟩,
   .regular ⟨.polynomial 7,[54, 11, 12, 82, 426],⟨areaIndex (0,1,9),true,(279191/1000000)⟩⟩, .regular ⟨.polynomial 92,[55, 461, 476, 9, 34],⟨areaIndex (0,2,5),true,(58831/500000)⟩⟩,
   .regular ⟨.polynomial 12,[56, 81, 11, 455, 424],⟨areaIndex (0,2,9),true,(61869/500000)⟩⟩, .regular ⟨.polynomial 93,[42, 46, 51, 79, 40],⟨areaIndex (1,2,4),true,(15399/50000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(15399/50000)⟩, ⟨areaIndex (0,2,9),true,(61869/500000)⟩, ⟨areaIndex (0,2,5),true,(58831/500000)⟩,
   ⟨areaIndex (0,1,9),true,(279191/1000000)⟩, ⟨areaIndex (3,4,5),true,(93619/250000)⟩, ⟨areaIndex (2,5,8),true,(12207/40000)⟩,
   ⟨areaIndex (1,2,8),true,(5694/15625)⟩, ⟨areaIndex (0,8,9),true,(66193/200000)⟩, ⟨areaIndex (4,7,9),false,(231059/500000)⟩,
   ⟨areaIndex (0,4,7),true,(325019/1000000)⟩, ⟨areaIndex (0,3,4),true,(24649/62500)⟩, ⟨areaIndex (0,2,7),false,(229649/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 52,[52, 83, 457, 47, 426],⟨areaIndex (2,5,9),true,(126637/1000000)⟩⟩, .regular ⟨.polynomial 53,[81, 0, 448, 48, 42],⟨areaIndex (2,4,9),true,(132031/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[45, 6, 53, 82, 43],⟨areaIndex (1,3,4),true,(247349/1000000)⟩⟩, .regular ⟨.polynomial 56,[13, 53, 469, 0, 436],⟨areaIndex (3,4,8),true,(163729/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[51, 443, 2, 8, 424],⟨areaIndex (2,3,4),true,(34299/250000)⟩⟩, .regular ⟨.polynomial 98,[484, 443, 469, 56, 39],⟨areaIndex (0,3,5),true,(16577/125000)⟩⟩,
   .regular ⟨.polynomial 99,[15, 27, 468, 71, 14],⟨areaIndex (0,2,7),true,(25417/200000)⟩⟩, .regular ⟨.polynomial 86,[473, 80, 471, 57, 44],⟨areaIndex (4,5,8),true,(123559/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[474, 458, 25, 58, 45],⟨areaIndex (4,7,8),true,(102389/1000000)⟩⟩, .regular ⟨.polynomial 107,[475, 57, 16, 59, 46],⟨areaIndex (4,8,9),true,(291053/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 2, 60, 15, 44],⟨areaIndex (2,4,8),true,(148407/500000)⟩⟩, .regular ⟨.polynomial 18,[63, 477, 16, 27, 17, 479, 441],⟨areaIndex (1,5,8),true,(318093/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(318093/1000000)⟩, ⟨areaIndex (2,4,8),true,(148407/500000)⟩, ⟨areaIndex (4,8,9),true,(291053/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(102389/1000000)⟩, ⟨areaIndex (4,5,8),true,(123559/1000000)⟩, ⟨areaIndex (0,2,7),true,(25417/200000)⟩,
   ⟨areaIndex (0,3,5),true,(16577/125000)⟩, ⟨areaIndex (2,3,4),true,(34299/250000)⟩, ⟨areaIndex (3,4,8),true,(163729/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(247349/1000000)⟩, ⟨areaIndex (2,4,9),true,(132031/1000000)⟩, ⟨areaIndex (2,5,9),true,(126637/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 87,[55, 474, 459, 79, 469, 483, 23],⟨areaIndex (1,3,9),true,(116113/500000)⟩⟩, .regular ⟨.polynomial 64,[13, 475, 11, 80, 470, 22, 24],⟨areaIndex (1,4,9),true,(403301/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 64, 452, 30, 478, 11, 438],⟨areaIndex (0,3,8),true,(146367/1000000)⟩⟩, .regular ⟨.polynomial 102,[29, 467, 10, 82, 25, 39, 445],⟨areaIndex (1,3,7),true,(81623/500000)⟩⟩,
   .regular ⟨.polynomial 20,[29, 466, 482, 40, 28, 468, 41],⟨areaIndex (0,1,7),true,(263397/1000000)⟩⟩, .regular ⟨.polynomial 66,[64, 467, 9, 41, 22, 469, 42],⟨areaIndex (1,5,7),true,(264207/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[34, 460, 68, 11, 484, 42, 55],⟨areaIndex (2,4,7),true,(66979/250000)⟩⟩, .regular ⟨.polynomial 94,[13, 461, 42, 41, 490, 24, 55],⟨areaIndex (3,5,7),true,(140649/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[459, 8, 6, 458, 7, 12, 50],⟨areaIndex (1,3,4),true,(124333/500000)⟩⟩, .regular ⟨.polynomial 103,[35, 12, 16, 38, 31, 463, 451],⟨areaIndex (3,7,8),true,(13757/125000)⟩⟩,
   .regular ⟨.polynomial 68,[20, 39, 37, 464, 23, 13, 452],⟨areaIndex (7,8,9),true,(109397/1000000)⟩⟩, .regular ⟨.polynomial 89,[81, 0, 29, 485, 42, 44, 59],⟨areaIndex (1,7,9),true,(647/3125)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(647/3125)⟩, ⟨areaIndex (7,8,9),true,(109397/1000000)⟩, ⟨areaIndex (3,7,8),true,(13757/125000)⟩,
   ⟨areaIndex (1,3,4),true,(124333/500000)⟩, ⟨areaIndex (3,5,7),true,(140649/1000000)⟩, ⟨areaIndex (2,4,7),true,(66979/250000)⟩,
   ⟨areaIndex (1,5,7),true,(264207/1000000)⟩, ⟨areaIndex (0,1,7),true,(263397/1000000)⟩, ⟨areaIndex (1,3,7),true,(81623/500000)⟩,
   ⟨areaIndex (0,3,8),true,(146367/1000000)⟩, ⟨areaIndex (1,4,9),true,(403301/1000000)⟩, ⟨areaIndex (1,3,9),true,(116113/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 70,[43, 60, 30],⟨areaIndex (0,1,2),true,(122707/500000)⟩⟩, .regular ⟨.polynomial 32,[18, 496, 63],⟨areaIndex (0,2,3),true,(418171/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[62, 11, 44],⟨areaIndex (0,2,3),false,(728189/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 44, 469],⟨areaIndex (0,2,8),true,(70227/200000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 494, 24],⟨areaIndex (0,3,4),true,(50387/125000)⟩⟩, .regular ⟨.polynomial 72,[495, 46, 20],⟨areaIndex (0,4,7),true,(326439/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[496, 37, 20],⟨areaIndex (0,4,9),true,(357509/500000)⟩⟩, .regular ⟨.polynomial 74,[48, 493, 8],⟨areaIndex (0,8,9),true,(333447/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[38, 20, 65],⟨areaIndex (1,2,5),true,(17343/62500)⟩⟩, .regular ⟨.polynomial 95,[17, 15, 13],⟨areaIndex (1,3,5),true,(284051/500000)⟩⟩,
   .regular ⟨.polynomial 76,[486, 484, 25],⟨areaIndex (1,4,8),true,(288389/1000000)⟩⟩, .regular ⟨.polynomial 96,[485, 11, 12],⟨areaIndex (1,8,9),true,(409437/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(409437/1000000)⟩, ⟨areaIndex (1,4,8),true,(288389/1000000)⟩, ⟨areaIndex (1,3,5),true,(284051/500000)⟩,
   ⟨areaIndex (1,2,5),true,(17343/62500)⟩, ⟨areaIndex (0,8,9),true,(333447/1000000)⟩, ⟨areaIndex (0,4,9),true,(357509/500000)⟩,
   ⟨areaIndex (0,4,7),true,(326439/1000000)⟩, ⟨areaIndex (0,3,4),true,(50387/125000)⟩, ⟨areaIndex (0,2,8),true,(70227/200000)⟩,
   ⟨areaIndex (0,2,3),false,(728189/1000000)⟩, ⟨areaIndex (0,2,3),true,(418171/1000000)⟩, ⟨areaIndex (0,1,2),true,(122707/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 109,[74, 480, 16],⟨areaIndex (2,3,5),true,(86347/200000)⟩⟩, .regular ⟨.polynomial 37,[26, 42, 29],⟨areaIndex (2,4,5),true,(181387/250000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 476, 30],⟨areaIndex (3,4,5),true,(5942/15625)⟩⟩, .regular ⟨.polynomial 77,[31, 30, 68],⟨areaIndex (4,5,7),true,(345123/1000000)⟩⟩,
   .support 105 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1023/1000)⟩ [60, 68] ⟨areaIndex (1,2,3),false,(619337/1000000)⟩, .regular ⟨.polynomial 79,[16],⟨areaIndex (1,2,3),true,(122707/500000)⟩⟩,
   .regular ⟨.polynomial 79,[1],⟨areaIndex (0,1,2),false,(619337/1000000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,5),false,(9683/15625)⟩⟩,
   .regular ⟨.polynomial 41,[7],⟨areaIndex (3,4,5),false,(113653/200000)⟩⟩, .regular ⟨.polynomial 42,[40],⟨areaIndex (2,4,5),false,(215701/250000)⟩⟩,
   .regular ⟨.polynomial 42,[8],⟨areaIndex (2,3,4),false,(68613/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[480, 499, 17, 30, 21, 5, 42],⟨areaIndex (2,3,7),true,(105543/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(105543/500000)⟩, ⟨areaIndex (2,3,4),false,(68613/250000)⟩, ⟨areaIndex (2,4,5),false,(215701/250000)⟩,
   ⟨areaIndex (3,4,5),false,(113653/200000)⟩, ⟨areaIndex (2,3,5),false,(9683/15625)⟩, ⟨areaIndex (0,1,2),false,(619337/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(122707/500000)⟩, ⟨areaIndex (1,2,3),false,(619337/1000000)⟩, ⟨areaIndex (4,5,7),true,(345123/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(5942/15625)⟩, ⟨areaIndex (2,4,5),true,(181387/250000)⟩, ⟨areaIndex (2,3,5),true,(86347/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[481, 13, 514, 67, 481],⟨areaIndex (0,1,8),false,(450347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[482, 14, 515, 68, 24, 479],⟨areaIndex (0,2,8),false,(449893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[483, 15, 516, 69, 53, 477],⟨areaIndex (0,8,9),false,(445337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[484, 16, 517, 70, 530, 475],⟨areaIndex (1,5,8),false,(13909/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[485, 17, 518, 71, 54, 19, 6],⟨areaIndex (2,5,8),false,(79069/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[486, 18, 519, 72, 54, 510, 51],⟨areaIndex (2,8,9),true,(29841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[487, 19, 520, 73, 25, 33],⟨areaIndex (3,4,8),true,(16757/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[488, 20, 521, 74, 24, 41],⟨areaIndex (4,8,9),true,(146507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[29, 8, 527, 49, 520, 61, 494],⟨areaIndex (5,7,8),true,(120097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, true⟩,[487, 38, 27, 50, 14, 483],⟨areaIndex (1,2,7),false,(220503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,3, true⟩,[488, 39, 28, 51, 492, 16, 483],⟨areaIndex (1,3,7),false,(444679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[489, 48, 525, 31, 493, 17, 484],⟨areaIndex (1,3,8),false,(88993/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(88993/125000)⟩, ⟨areaIndex (1,3,7),false,(444679/1000000)⟩, ⟨areaIndex (1,2,7),false,(220503/500000)⟩,
   ⟨areaIndex (5,7,8),true,(120097/1000000)⟩, ⟨areaIndex (4,8,9),true,(146507/500000)⟩, ⟨areaIndex (3,4,8),true,(16757/100000)⟩,
   ⟨areaIndex (2,8,9),true,(29841/250000)⟩, ⟨areaIndex (2,5,8),false,(79069/200000)⟩, ⟨areaIndex (1,5,8),false,(13909/31250)⟩,
   ⟨areaIndex (0,8,9),false,(445337/1000000)⟩, ⟨areaIndex (0,2,8),false,(449893/1000000)⟩, ⟨areaIndex (0,1,8),false,(450347/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[490, 49, 526, 32, 493, 60],⟨areaIndex (1,4,8),false,(380221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,9, true⟩,[11, 503, 78, 54, 62, 10],⟨areaIndex (0,7,9),false,(187513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[12, 504, 79, 55, 31, 60, 6],⟨areaIndex (4,7,9),true,(298017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[490, 0, 525, 33, 493, 61],⟨areaIndex (2,4,7),false,(412483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[13, 41, 526, 81, 39, 70, 521],⟨areaIndex (1,2,7),true,(2339/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[5, 43, 515, 49, 544, 59, 529],⟨areaIndex (0,5,7),true,(49087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[490, 58, 54, 31, 24, 61, 29],⟨areaIndex (2,3,8),true,(49743/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[6, 58, 517, 519, 524, 65, 13],⟨areaIndex (2,7,9),true,(21799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[22, 28, 512, 49, 21, 24],⟨areaIndex (2,3,7),false,(83653/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[23, 29, 513, 50, 22, 24],⟨areaIndex (3,4,7),false,(24343/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[24, 62, 75, 59, 45, 86, 549],⟨areaIndex (0,1,8),true,(85113/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[25, 63, 76, 60, 24, 27],⟨areaIndex (2,3,8),false,(408847/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(408847/1000000)⟩, ⟨areaIndex (0,1,8),true,(85113/250000)⟩, ⟨areaIndex (3,4,7),false,(24343/62500)⟩,
   ⟨areaIndex (2,3,7),false,(83653/250000)⟩, ⟨areaIndex (2,7,9),true,(21799/200000)⟩, ⟨areaIndex (2,3,8),true,(49743/200000)⟩,
   ⟨areaIndex (0,5,7),true,(49087/500000)⟩, ⟨areaIndex (1,2,7),true,(2339/12500)⟩, ⟨areaIndex (2,4,7),false,(412483/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(298017/1000000)⟩, ⟨areaIndex (0,7,9),false,(187513/1000000)⟩, ⟨areaIndex (1,4,8),false,(380221/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[26, 64, 77, 61, 26],⟨areaIndex (2,4,8),false,(43407/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[28, 65, 511, 18, 544, 43, 7],⟨areaIndex (0,7,8),true,(132729/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 524],⟨areaIndex (0,1,4),true,(732579/1000000)⟩⟩, .regular ⟨.polynomial 97,[68, 546, 27],⟨areaIndex (0,2,3),true,(431171/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[48, 542, 65],⟨areaIndex (0,2,4),true,(740949/1000000)⟩⟩, .regular ⟨.polynomial 44,[70, 3, 519],⟨areaIndex (0,2,8),true,(176407/500000)⟩⟩,
   .regular ⟨.polynomial 44,[28, 4, 520],⟨areaIndex (0,2,7),false,(56041/250000)⟩⟩, .regular ⟨.polynomial 45,[64, 545, 24],⟨areaIndex (0,3,4),true,(406937/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[546, 6, 71],⟨areaIndex (0,4,7),true,(164059/500000)⟩⟩, .regular ⟨.polynomial 4,[508, 0, 543],⟨areaIndex (4,7,9),false,(459019/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[548, 50, 26],⟨areaIndex (0,4,9),true,(719461/1000000)⟩⟩, .regular ⟨.polynomial 81,[9, 545, 60],⟨areaIndex (0,8,9),true,(167563/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(167563/500000)⟩, ⟨areaIndex (0,4,9),true,(719461/1000000)⟩, ⟨areaIndex (4,7,9),false,(459019/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(164059/500000)⟩, ⟨areaIndex (0,3,4),true,(406937/1000000)⟩, ⟨areaIndex (0,2,7),false,(56041/250000)⟩,
   ⟨areaIndex (0,2,8),true,(176407/500000)⟩, ⟨areaIndex (0,2,4),true,(740949/1000000)⟩, ⟨areaIndex (0,2,3),true,(431171/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(732579/1000000)⟩, ⟨areaIndex (0,7,8),true,(132729/1000000)⟩, ⟨areaIndex (2,4,8),false,(43407/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 48,[19, 534, 526],⟨areaIndex (1,2,8),true,(1166/3125)⟩⟩, .regular ⟨.polynomial 110,[37, 529, 65],⟨areaIndex (2,3,5),true,(88947/200000)⟩⟩,
   .regular ⟨.polynomial 49,[530, 528, 29],⟨areaIndex (2,5,8),true,(306097/1000000)⟩⟩, .regular ⟨.polynomial 50,[32, 525, 79],⟨areaIndex (3,4,5),true,(384129/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[63, 552, 567, 10, 39],⟨areaIndex (0,2,5),true,(61769/500000)⟩⟩, .regular ⟨.polynomial 12,[64, 87, 12, 546, 515],⟨areaIndex (0,2,9),true,(65287/500000)⟩⟩,
   .regular ⟨.polynomial 93,[48, 52, 57, 85, 46],⟨areaIndex (1,2,4),true,(174379/500000)⟩⟩, .regular ⟨.polynomial 52,[58, 89, 548, 53, 517],⟨areaIndex (2,5,9),true,(67093/500000)⟩⟩,
   .regular ⟨.polynomial 53,[87, 0, 539, 54, 48],⟨areaIndex (2,4,9),true,(138589/1000000)⟩⟩, .regular ⟨.polynomial 106,[51, 5, 59, 88, 49],⟨areaIndex (1,3,4),true,(27789/100000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 59, 560, 0, 527],⟨areaIndex (3,4,8),true,(172169/1000000)⟩⟩, .regular ⟨.polynomial 58,[57, 534, 2, 7, 515],⟨areaIndex (2,3,4),true,(71421/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(71421/500000)⟩, ⟨areaIndex (3,4,8),true,(172169/1000000)⟩, ⟨areaIndex (1,3,4),true,(27789/100000)⟩,
   ⟨areaIndex (2,4,9),true,(138589/1000000)⟩, ⟨areaIndex (2,5,9),true,(67093/500000)⟩, ⟨areaIndex (1,2,4),true,(174379/500000)⟩,
   ⟨areaIndex (0,2,9),true,(65287/500000)⟩, ⟨areaIndex (0,2,5),true,(61769/500000)⟩, ⟨areaIndex (3,4,5),true,(384129/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(306097/1000000)⟩, ⟨areaIndex (2,3,5),true,(88947/200000)⟩, ⟨areaIndex (1,2,8),true,(1166/3125)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 98,[575, 534, 560, 62, 44],⟨areaIndex (0,3,5),true,(27627/200000)⟩⟩, .regular ⟨.polynomial 99,[16, 29, 559, 78, 15],⟨areaIndex (0,2,7),true,(132193/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[20, 63, 564, 13, 49],⟨areaIndex (2,4,8),true,(302983/1000000)⟩⟩, .regular ⟨.polynomial 60,[565, 549, 25, 64, 50],⟨areaIndex (4,7,8),true,(521/5000)⟩⟩,
   .regular ⟨.polynomial 107,[566, 64, 16, 65, 51],⟨areaIndex (4,8,9),true,(74789/250000)⟩⟩, .regular ⟨.polynomial 111,[567, 14, 565, 2, 51],⟨areaIndex (4,5,8),true,(62953/500000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 0, 67, 15, 50],⟨areaIndex (2,4,8),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 64,[12, 565, 10, 86, 560, 22, 24],⟨areaIndex (1,4,9),true,(443663/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 69, 542, 29, 568, 10, 528],⟨areaIndex (0,3,8),true,(30357/200000)⟩⟩, .regular ⟨.polynomial 20,[28, 555, 571, 40, 27, 557, 32],⟨areaIndex (0,1,7),true,(27443/100000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 88, 18, 41, 20, 558, 60],⟨areaIndex (1,3,7),true,(34997/200000)⟩⟩, .regular ⟨.polynomial 66,[69, 557, 5, 42, 20, 559, 34],⟨areaIndex (1,5,7),true,(275307/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(275307/1000000)⟩, ⟨areaIndex (1,3,7),true,(34997/200000)⟩, ⟨areaIndex (0,1,7),true,(27443/100000)⟩,
   ⟨areaIndex (0,3,8),true,(30357/200000)⟩, ⟨areaIndex (1,4,9),true,(443663/1000000)⟩, ⟨areaIndex (2,4,8),true,(303879/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(62953/500000)⟩, ⟨areaIndex (4,8,9),true,(74789/250000)⟩, ⟨areaIndex (4,7,8),true,(521/5000)⟩,
   ⟨areaIndex (2,4,8),true,(302983/1000000)⟩, ⟨areaIndex (0,2,7),true,(132193/1000000)⟩, ⟨areaIndex (0,3,5),true,(27627/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 25,[33, 550, 73, 10, 574, 43, 59],⟨areaIndex (2,4,7),true,(274577/1000000)⟩⟩, .regular ⟨.polynomial 94,[12, 551, 43, 42, 580, 22, 59],⟨areaIndex (3,5,7),true,(146103/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[85, 8, 19, 574, 35, 23, 540],⟨areaIndex (1,5,8),true,(326203/1000000)⟩⟩, .regular ⟨.polynomial 113,[69, 9, 15, 0, 20, 549, 58],⟨areaIndex (1,3,4),true,(139029/500000)⟩⟩,
   .regular ⟨.polynomial 103,[36, 12, 16, 38, 32, 554, 542],⟨areaIndex (3,7,8),true,(57699/500000)⟩⟩, .regular ⟨.polynomial 68,[20, 39, 30, 555, 23, 13, 543],⟨areaIndex (7,8,9),true,(112197/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[89, 0, 29, 576, 43, 46, 64],⟨areaIndex (1,7,9),true,(220813/1000000)⟩⟩, .regular ⟨.polynomial 70,[44, 65, 30],⟨areaIndex (0,1,2),true,(263679/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[10, 54, 1],⟨areaIndex (0,1,9),true,(30773/100000)⟩⟩, .regular ⟨.polynomial 32,[19, 588, 69],⟨areaIndex (0,2,3),true,(436279/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[68, 13, 46],⟨areaIndex (0,2,3),false,(141391/200000)⟩⟩, .regular ⟨.polynomial 33,[21, 45, 561],⟨areaIndex (0,2,8),true,(178961/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(178961/500000)⟩, ⟨areaIndex (0,2,3),false,(141391/200000)⟩, ⟨areaIndex (0,2,3),true,(436279/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(30773/100000)⟩, ⟨areaIndex (0,1,2),true,(263679/1000000)⟩, ⟨areaIndex (1,7,9),true,(220813/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(112197/1000000)⟩, ⟨areaIndex (3,7,8),true,(57699/500000)⟩, ⟨areaIndex (1,3,4),true,(139029/500000)⟩,
   ⟨areaIndex (1,5,8),true,(326203/1000000)⟩, ⟨areaIndex (3,5,7),true,(146103/1000000)⟩, ⟨areaIndex (2,4,7),true,(274577/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 34,[15, 586, 25],⟨areaIndex (0,3,4),true,(208477/500000)⟩⟩, .regular ⟨.polynomial 72,[587, 47, 21],⟨areaIndex (0,4,7),true,(329929/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[588, 38, 21],⟨areaIndex (0,4,9),true,(363641/500000)⟩⟩, .regular ⟨.polynomial 115,[65, 575, 59],⟨areaIndex (1,2,4),false,(760489/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[39, 13, 71],⟨areaIndex (1,2,5),true,(151989/500000)⟩⟩, .regular ⟨.polynomial 116,[66, 577, 55],⟨areaIndex (1,3,4),false,(741167/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[19, 18, 16],⟨areaIndex (1,3,5),true,(119279/200000)⟩⟩, .regular ⟨.polynomial 76,[579, 577, 27],⟨areaIndex (1,4,8),true,(1451/5000)⟩⟩,
   .regular ⟨.polynomial 109,[80, 572, 18],⟨areaIndex (2,3,5),true,(450189/1000000)⟩⟩, .regular ⟨.polynomial 37,[26, 42, 27],⟨areaIndex (2,4,5),true,(367941/500000)⟩⟩,
   .regular ⟨.polynomial 38,[35, 568, 28],⟨areaIndex (3,4,5),true,(15643/40000)⟩⟩, .regular ⟨.polynomial 77,[29, 31, 74],⟨areaIndex (4,5,7),true,(350203/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(350203/1000000)⟩, ⟨areaIndex (3,4,5),true,(15643/40000)⟩, ⟨areaIndex (2,4,5),true,(367941/500000)⟩,
   ⟨areaIndex (2,3,5),true,(450189/1000000)⟩, ⟨areaIndex (1,4,8),true,(1451/5000)⟩, ⟨areaIndex (1,3,5),true,(119279/200000)⟩,
   ⟨areaIndex (1,3,4),false,(741167/1000000)⟩, ⟨areaIndex (1,2,5),true,(151989/500000)⟩, ⟨areaIndex (1,2,4),false,(760489/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(363641/500000)⟩, ⟨areaIndex (0,4,7),true,(329929/1000000)⟩, ⟨areaIndex (0,3,4),true,(208477/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.support 105 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1023/1000)⟩ [63, 74] ⟨areaIndex (1,2,3),false,(117633/200000)⟩, .regular ⟨.polynomial 79,[17],⟨areaIndex (1,2,3),true,(263679/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[1],⟨areaIndex (0,1,2),false,(117633/200000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,5),false,(24357/40000)⟩⟩,
   .regular ⟨.polynomial 41,[7],⟨areaIndex (3,4,5),false,(549811/1000000)⟩⟩, .regular ⟨.polynomial 42,[41],⟨areaIndex (2,4,5),false,(428579/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8],⟨areaIndex (2,3,4),false,(132059/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[572, 591, 17, 33, 21, 5, 43],⟨areaIndex (2,3,7),true,(44717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[573, 12, 606, 69, 573],⟨areaIndex (0,1,8),false,(56067/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[574, 13, 607, 70, 25, 571],⟨areaIndex (0,2,8),false,(445931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[575, 14, 608, 71, 25, 569],⟨areaIndex (0,8,9),false,(440229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[576, 15, 609, 72, 622, 567],⟨areaIndex (1,5,8),false,(221483/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(221483/500000)⟩, ⟨areaIndex (0,8,9),false,(440229/1000000)⟩, ⟨areaIndex (0,2,8),false,(445931/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(56067/125000)⟩, ⟨areaIndex (2,3,7),true,(44717/200000)⟩, ⟨areaIndex (2,3,4),false,(132059/500000)⟩,
   ⟨areaIndex (2,4,5),false,(428579/500000)⟩, ⟨areaIndex (3,4,5),false,(549811/1000000)⟩, ⟨areaIndex (2,3,5),false,(24357/40000)⟩,
   ⟨areaIndex (0,1,2),false,(117633/200000)⟩, ⟨areaIndex (1,2,3),true,(263679/1000000)⟩, ⟨areaIndex (1,2,3),false,(117633/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[577, 16, 610, 73, 55, 19, 6],⟨areaIndex (2,5,8),false,(385153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[578, 17, 611, 74, 55, 602, 52],⟨areaIndex (2,8,9),true,(12477/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[579, 18, 612, 75, 25, 34],⟨areaIndex (3,4,8),true,(176569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[580, 19, 613, 76, 24, 43],⟨areaIndex (4,8,9),true,(303363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[29, 8, 619, 50, 612, 61, 586],⟨areaIndex (5,7,8),true,(15129/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, true⟩,[579, 40, 27, 51, 14, 25],⟨areaIndex (1,2,7),false,(84441/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,3, true⟩,[580, 41, 28, 52, 584, 16, 24],⟨areaIndex (1,3,7),false,(6719/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[581, 48, 617, 31, 585, 17, 25],⟨areaIndex (1,3,8),false,(43863/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[582, 49, 618, 32, 585, 61],⟨areaIndex (1,4,8),false,(92379/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[11, 595, 79, 55, 30, 60, 5],⟨areaIndex (4,7,9),true,(4847/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[11, 40, 616, 80, 38, 69, 611],⟨areaIndex (1,2,7),true,(7827/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 42, 605, 48, 634, 58, 619],⟨areaIndex (0,5,7),true,(98981/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(98981/1000000)⟩, ⟨areaIndex (1,2,7),true,(7827/40000)⟩, ⟨areaIndex (4,7,9),true,(4847/15625)⟩,
   ⟨areaIndex (1,4,8),false,(92379/250000)⟩, ⟨areaIndex (1,3,8),false,(43863/62500)⟩, ⟨areaIndex (1,3,7),false,(6719/15625)⟩,
   ⟨areaIndex (1,2,7),false,(84441/200000)⟩, ⟨areaIndex (5,7,8),true,(15129/125000)⟩, ⟨areaIndex (4,8,9),true,(303363/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(176569/1000000)⟩, ⟨areaIndex (2,8,9),true,(12477/100000)⟩, ⟨areaIndex (2,5,8),false,(385153/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[580, 54, 45, 28, 22, 60, 27],⟨areaIndex (2,3,8),true,(261273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[4, 57, 607, 609, 614, 64, 11],⟨areaIndex (2,7,9),true,(112469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[20, 26, 602, 49, 19, 22],⟨areaIndex (2,3,7),false,(32273/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[21, 27, 603, 50, 20, 22],⟨areaIndex (3,4,7),false,(186717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[22, 58, 73, 57, 44, 85, 639],⟨areaIndex (0,1,8),true,(86617/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[23, 59, 74, 58, 22, 25],⟨areaIndex (2,3,8),false,(396349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[24, 60, 75, 59, 24],⟨areaIndex (2,4,8),false,(85031/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[26, 61, 601, 16, 634, 41, 7],⟨areaIndex (0,7,8),true,(134997/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 614],⟨areaIndex (0,1,4),true,(734847/1000000)⟩⟩, .regular ⟨.polynomial 97,[67, 636, 25],⟨areaIndex (0,2,3),true,(224389/500000)⟩⟩,
   .regular ⟨.polynomial 3,[46, 632, 63],⟨areaIndex (0,2,4),true,(754801/1000000)⟩⟩, .regular ⟨.polynomial 44,[69, 3, 609],⟨areaIndex (0,2,8),true,(36019/100000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(36019/100000)⟩, ⟨areaIndex (0,2,4),true,(754801/1000000)⟩, ⟨areaIndex (0,2,3),true,(224389/500000)⟩,
   ⟨areaIndex (0,1,4),true,(734847/1000000)⟩, ⟨areaIndex (0,7,8),true,(134997/1000000)⟩, ⟨areaIndex (2,4,8),false,(85031/200000)⟩,
   ⟨areaIndex (2,3,8),false,(396349/1000000)⟩, ⟨areaIndex (0,1,8),true,(86617/250000)⟩, ⟨areaIndex (3,4,7),false,(186717/500000)⟩,
   ⟨areaIndex (2,3,7),false,(32273/100000)⟩, ⟨areaIndex (2,7,9),true,(112469/1000000)⟩, ⟨areaIndex (2,3,8),true,(261273/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 44,[26, 4, 610],⟨areaIndex (0,2,7),false,(108967/500000)⟩⟩, .regular ⟨.polynomial 45,[64, 635, 22],⟨areaIndex (0,3,4),true,(210677/500000)⟩⟩,
   .regular ⟨.polynomial 47,[636, 6, 70],⟨areaIndex (0,4,7),true,(332197/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 633, 17],⟨areaIndex (0,4,9),true,(147081/200000)⟩⟩,
   .regular ⟨.polynomial 4,[599, 1, 634],⟨areaIndex (4,7,9),false,(22747/50000)⟩⟩, .regular ⟨.polynomial 48,[18, 623, 615],⟨areaIndex (1,2,8),true,(15267/40000)⟩⟩,
   .regular ⟨.polynomial 110,[34, 618, 64],⟨areaIndex (2,3,5),true,(14459/31250)⟩⟩, .regular ⟨.polynomial 49,[619, 617, 26],⟨areaIndex (2,5,8),true,(38379/125000)⟩⟩,
   .regular ⟨.polynomial 50,[29, 614, 74],⟨areaIndex (3,4,5),true,(15819/40000)⟩⟩, .regular ⟨.polynomial 92,[61, 641, 656, 9, 36],⟨areaIndex (0,2,5),true,(129353/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[62, 85, 11, 635, 54],⟨areaIndex (0,2,9),true,(35089/250000)⟩⟩, .regular ⟨.polynomial 93,[45, 49, 54, 83, 43],⟨areaIndex (1,2,4),true,(389961/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(389961/1000000)⟩, ⟨areaIndex (0,2,9),true,(35089/250000)⟩, ⟨areaIndex (0,2,5),true,(129353/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(15819/40000)⟩, ⟨areaIndex (2,5,8),true,(38379/125000)⟩, ⟨areaIndex (2,3,5),true,(14459/31250)⟩,
   ⟨areaIndex (1,2,8),true,(15267/40000)⟩, ⟨areaIndex (4,7,9),false,(22747/50000)⟩, ⟨areaIndex (0,4,9),true,(147081/200000)⟩,
   ⟨areaIndex (0,4,7),true,(332197/1000000)⟩, ⟨areaIndex (0,3,4),true,(210677/500000)⟩, ⟨areaIndex (0,2,7),false,(108967/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 52,[55, 87, 637, 50, 56],⟨areaIndex (2,5,9),true,(72693/500000)⟩⟩, .regular ⟨.polynomial 53,[85, 0, 628, 51, 45],⟨areaIndex (2,4,9),true,(73247/500000)⟩⟩,
   .regular ⟨.polynomial 106,[48, 5, 55, 86, 46],⟨areaIndex (1,3,4),true,(19447/62500)⟩⟩, .regular ⟨.polynomial 56,[13, 55, 649, 0, 616],⟨areaIndex (3,4,8),true,(36361/200000)⟩⟩,
   .regular ⟨.polynomial 117,[17, 623, 14, 2, 611],⟨areaIndex (2,3,4),true,(2342/15625)⟩⟩, .regular ⟨.polynomial 98,[664, 623, 649, 58, 41],⟨areaIndex (0,3,5),true,(144737/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[15, 28, 648, 77, 13],⟨areaIndex (0,2,7),true,(69127/500000)⟩⟩, .regular ⟨.polynomial 85,[19, 59, 653, 13, 46],⟨areaIndex (2,4,8),true,(312177/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[654, 638, 24, 60, 47],⟨areaIndex (4,7,8),true,(1666/15625)⟩⟩, .regular ⟨.polynomial 111,[655, 13, 653, 1, 47],⟨areaIndex (4,5,8),true,(129137/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 0, 62, 14, 46],⟨areaIndex (2,4,8),true,(156207/500000)⟩⟩, .regular ⟨.polynomial 64,[11, 653, 9, 85, 648, 20, 22],⟨areaIndex (1,4,9),true,(3079/6250)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(3079/6250)⟩, ⟨areaIndex (2,4,8),true,(156207/500000)⟩, ⟨areaIndex (4,5,8),true,(129137/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(1666/15625)⟩, ⟨areaIndex (2,4,8),true,(312177/1000000)⟩, ⟨areaIndex (0,2,7),true,(69127/500000)⟩,
   ⟨areaIndex (0,3,5),true,(144737/1000000)⟩, ⟨areaIndex (2,3,4),true,(2342/15625)⟩, ⟨areaIndex (3,4,8),true,(36361/200000)⟩,
   ⟨areaIndex (1,3,4),true,(19447/62500)⟩, ⟨areaIndex (2,4,9),true,(73247/500000)⟩, ⟨areaIndex (2,5,9),true,(72693/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 19,[6, 64, 630, 27, 656, 9, 616],⟨areaIndex (0,3,8),true,(15799/100000)⟩⟩, .regular ⟨.polynomial 20,[26, 643, 659, 38, 25, 645, 30],⟨areaIndex (0,1,7),true,(286699/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 86, 17, 39, 19, 646, 56],⟨areaIndex (1,3,7),true,(188623/1000000)⟩⟩, .regular ⟨.polynomial 66,[65, 645, 5, 40, 19, 647, 32],⟨areaIndex (1,5,7),true,(57513/200000)⟩⟩,
   .regular ⟨.polynomial 25,[31, 638, 68, 9, 662, 41, 55],⟨areaIndex (2,4,7),true,(56477/200000)⟩⟩, .regular ⟨.polynomial 94,[11, 639, 41, 40, 668, 21, 55],⟨areaIndex (3,5,7),true,(15221/100000)⟩⟩,
   .regular ⟨.polynomial 112,[82, 8, 18, 662, 33, 22, 628],⟨areaIndex (1,5,8),true,(83923/250000)⟩⟩, .regular ⟨.polynomial 113,[65, 9, 14, 0, 19, 637, 54],⟨areaIndex (1,3,4),true,(39151/125000)⟩⟩,
   .regular ⟨.polynomial 103,[34, 11, 15, 36, 30, 642, 630],⟨areaIndex (3,7,8),true,(1521/12500)⟩⟩, .regular ⟨.polynomial 68,[19, 37, 29, 643, 22, 12, 631],⟨areaIndex (7,8,9),true,(29247/250000)⟩⟩,
   .regular ⟨.polynomial 118,[67, 37, 632],⟨areaIndex (1,2,4),false,(146979/200000)⟩⟩, .regular ⟨.polynomial 70,[42, 61, 29],⟨areaIndex (0,1,2),true,(70553/250000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(70553/250000)⟩, ⟨areaIndex (1,2,4),false,(146979/200000)⟩, ⟨areaIndex (7,8,9),true,(29247/250000)⟩,
   ⟨areaIndex (3,7,8),true,(1521/12500)⟩, ⟨areaIndex (1,3,4),true,(39151/125000)⟩, ⟨areaIndex (1,5,8),true,(83923/250000)⟩,
   ⟨areaIndex (3,5,7),true,(15221/100000)⟩, ⟨areaIndex (2,4,7),true,(56477/200000)⟩, ⟨areaIndex (1,5,7),true,(57513/200000)⟩,
   ⟨areaIndex (1,3,7),true,(188623/1000000)⟩, ⟨areaIndex (0,1,7),true,(286699/1000000)⟩, ⟨areaIndex (0,3,8),true,(15799/100000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 119,[39, 631, 12],⟨areaIndex (0,1,9),true,(6947/20000)⟩⟩, .regular ⟨.polynomial 32,[18, 676, 65],⟨areaIndex (0,2,3),true,(454839/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[64, 13, 44],⟨areaIndex (0,2,3),false,(68429/100000)⟩⟩, .regular ⟨.polynomial 120,[39, 673, 16],⟨areaIndex (0,2,4),true,(191401/250000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 44, 650],⟨areaIndex (0,2,8),true,(366251/1000000)⟩⟩, .regular ⟨.polynomial 34,[16, 675, 25],⟨areaIndex (0,3,4),true,(86559/200000)⟩⟩,
   .regular ⟨.polynomial 72,[676, 46, 21],⟨areaIndex (0,4,7),true,(334621/1000000)⟩⟩, .regular ⟨.polynomial 90,[37, 12, 66],⟨areaIndex (1,2,5),true,(166107/500000)⟩⟩,
   .regular ⟨.polynomial 116,[61, 664, 52],⟨areaIndex (1,3,4),false,(14209/20000)⟩⟩, .regular ⟨.polynomial 95,[18, 17, 15],⟨areaIndex (1,3,5),true,(314199/500000)⟩⟩,
   .regular ⟨.polynomial 76,[666, 664, 25],⟨areaIndex (1,4,8),true,(18289/62500)⟩⟩, .regular ⟨.polynomial 109,[75, 659, 17],⟨areaIndex (2,3,5),true,(93759/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(93759/200000)⟩, ⟨areaIndex (1,4,8),true,(18289/62500)⟩, ⟨areaIndex (1,3,5),true,(314199/500000)⟩,
   ⟨areaIndex (1,3,4),false,(14209/20000)⟩, ⟨areaIndex (1,2,5),true,(166107/500000)⟩, ⟨areaIndex (0,4,7),true,(334621/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(86559/200000)⟩, ⟨areaIndex (0,2,8),true,(366251/1000000)⟩, ⟨areaIndex (0,2,4),true,(191401/250000)⟩,
   ⟨areaIndex (0,2,3),false,(68429/100000)⟩, ⟨areaIndex (0,2,3),true,(454839/1000000)⟩, ⟨areaIndex (0,1,9),true,(6947/20000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 37,[25, 40, 26],⟨areaIndex (2,4,5),true,(748583/1000000)⟩⟩, .regular ⟨.polynomial 38,[33, 655, 27],⟨areaIndex (3,4,5),true,(201971/500000)⟩⟩,
   .regular ⟨.polynomial 77,[28, 29, 69],⟨areaIndex (4,5,7),true,(356793/1000000)⟩⟩, .support 105 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1023/1000)⟩ [60, 69] ⟨areaIndex (1,2,3),false,(549527/1000000)⟩,
   .regular ⟨.polynomial 79,[16],⟨areaIndex (1,2,3),true,(70553/250000)⟩⟩, .regular ⟨.polynomial 79,[1],⟨areaIndex (0,1,2),false,(549527/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,5),false,(298029/500000)⟩⟩, .regular ⟨.polynomial 41,[7],⟨areaIndex (3,4,5),false,(106241/200000)⟩⟩,
   .regular ⟨.polynomial 42,[39],⟨areaIndex (2,4,5),false,(13283/15625)⟩⟩, .regular ⟨.polynomial 42,[8],⟨areaIndex (2,3,4),false,(251417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[659, 678, 15, 32, 20, 5, 41],⟨areaIndex (2,3,7),true,(118611/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[660, 12, 693, 66, 660],⟨areaIndex (0,1,8),false,(13941/31250)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(13941/31250)⟩, ⟨areaIndex (2,3,7),true,(118611/500000)⟩, ⟨areaIndex (2,3,4),false,(251417/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(13283/15625)⟩, ⟨areaIndex (3,4,5),false,(106241/200000)⟩, ⟨areaIndex (2,3,5),false,(298029/500000)⟩,
   ⟨areaIndex (0,1,2),false,(549527/1000000)⟩, ⟨areaIndex (1,2,3),true,(70553/250000)⟩, ⟨areaIndex (1,2,3),false,(549527/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(356793/1000000)⟩, ⟨areaIndex (3,4,5),true,(201971/500000)⟩, ⟨areaIndex (2,4,5),true,(748583/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[661, 13, 694, 67, 24, 658],⟨areaIndex (0,2,8),false,(44129/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[662, 14, 695, 68, 24, 656],⟨areaIndex (0,8,9),false,(216617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[663, 15, 696, 69, 22, 50],⟨areaIndex (2,4,8),true,(978/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[664, 16, 697, 70, 53, 19, 6],⟨areaIndex (2,5,8),false,(373313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[665, 17, 698, 71, 53, 689, 50],⟨areaIndex (2,8,9),true,(16493/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[666, 18, 699, 72, 23, 33],⟨areaIndex (3,4,8),true,(23411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 7, 705, 47, 698, 58, 672],⟨areaIndex (5,7,8),true,(15261/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[665, 4, 701, 26, 669, 14, 22],⟨areaIndex (1,3,8),false,(342901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[666, 5, 702, 27, 669, 56],⟨areaIndex (1,4,8),false,(5583/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[8, 679, 73, 50, 15, 9],⟨areaIndex (0,1,7),false,(200659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 36, 700, 74, 34, 64, 695],⟨areaIndex (1,2,7),true,(103031/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 38, 689, 44, 718, 53, 703],⟨areaIndex (0,5,7),true,(20003/200000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(20003/200000)⟩, ⟨areaIndex (1,2,7),true,(103031/500000)⟩, ⟨areaIndex (0,1,7),false,(200659/500000)⟩,
   ⟨areaIndex (1,4,8),false,(5583/15625)⟩, ⟨areaIndex (1,3,8),false,(342901/500000)⟩, ⟨areaIndex (5,7,8),true,(15261/125000)⟩,
   ⟨areaIndex (3,4,8),true,(23411/125000)⟩, ⟨areaIndex (2,8,9),true,(16493/125000)⟩, ⟨areaIndex (2,5,8),false,(373313/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(978/3125)⟩, ⟨areaIndex (0,8,9),false,(216617/500000)⟩, ⟨areaIndex (0,2,8),false,(44129/100000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[664, 50, 41, 25, 19, 55, 24],⟨areaIndex (2,3,8),true,(137563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,8, false⟩,[4, 52, 691, 693, 13, 707],⟨areaIndex (0,7,8),false,(94841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[5, 53, 692, 694, 699, 60, 9],⟨areaIndex (2,7,9),true,(117059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[18, 24, 687, 46, 17, 20],⟨areaIndex (2,3,7),false,(308189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[19, 54, 68, 13, 40, 79, 723],⟨areaIndex (0,1,8),true,(88389/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[20, 55, 69, 14, 20],⟨areaIndex (2,4,8),false,(413943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[22, 56, 684, 12, 717, 35, 6],⟨areaIndex (0,7,8),true,(68887/500000)⟩⟩, .regular ⟨.polynomial 2,[2, 713, 32],⟨areaIndex (0,1,4),true,(36959/50000)⟩⟩,
   .regular ⟨.polynomial 97,[61, 719, 21],⟨areaIndex (0,2,3),true,(117119/250000)⟩⟩, .regular ⟨.polynomial 3,[40, 715, 18],⟨areaIndex (0,2,4),true,(772211/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[63, 3, 692],⟨areaIndex (0,2,8),true,(92257/250000)⟩⟩, .regular ⟨.polynomial 44,[22, 4, 693],⟨areaIndex (0,2,7),false,(52629/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(52629/250000)⟩, ⟨areaIndex (0,2,8),true,(92257/250000)⟩, ⟨areaIndex (0,2,4),true,(772211/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(117119/250000)⟩, ⟨areaIndex (0,1,4),true,(36959/50000)⟩, ⟨areaIndex (0,7,8),true,(68887/500000)⟩,
   ⟨areaIndex (2,4,8),false,(413943/1000000)⟩, ⟨areaIndex (0,1,8),true,(88389/250000)⟩, ⟨areaIndex (2,3,7),false,(308189/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(117059/1000000)⟩, ⟨areaIndex (0,7,8),false,(94841/500000)⟩, ⟨areaIndex (2,3,8),true,(137563/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 45,[59, 718, 18],⟨areaIndex (0,3,4),true,(219139/500000)⟩⟩, .regular ⟨.polynomial 47,[719, 6, 64],⟨areaIndex (0,4,7),true,(168699/500000)⟩⟩,
   .regular ⟨.polynomial 4,[681, 0, 716],⟨areaIndex (4,7,9),false,(449739/1000000)⟩⟩, .regular ⟨.polynomial 48,[16, 705, 697],⟨areaIndex (1,2,8),true,(196031/500000)⟩⟩,
   .regular ⟨.polynomial 121,[41, 57, 66],⟨areaIndex (1,4,5),true,(757453/1000000)⟩⟩, .regular ⟨.polynomial 110,[30, 701, 59],⟨areaIndex (2,3,5),true,(7538/15625)⟩⟩,
   .regular ⟨.polynomial 122,[27, 82, 68],⟨areaIndex (2,4,5),true,(749129/1000000)⟩⟩, .regular ⟨.polynomial 49,[703, 701, 24],⟨areaIndex (2,5,8),true,(38511/125000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 698, 70],⟨areaIndex (3,4,5),true,(16377/40000)⟩⟩, .regular ⟨.polynomial 92,[57, 725, 740, 10, 33],⟨areaIndex (0,2,5),true,(67881/500000)⟩⟩,
   .regular ⟨.polynomial 93,[41, 3, 50, 77, 39],⟨areaIndex (1,2,4),true,(17529/40000)⟩⟩, .regular ⟨.polynomial 52,[51, 81, 720, 4, 60],⟨areaIndex (2,5,9),true,(2516/15625)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(2516/15625)⟩, ⟨areaIndex (1,2,4),true,(17529/40000)⟩, ⟨areaIndex (0,2,5),true,(67881/500000)⟩,
   ⟨areaIndex (3,4,5),true,(16377/40000)⟩, ⟨areaIndex (2,5,8),true,(38511/125000)⟩, ⟨areaIndex (2,4,5),true,(749129/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(7538/15625)⟩, ⟨areaIndex (1,4,5),true,(757453/1000000)⟩, ⟨areaIndex (1,2,8),true,(196031/500000)⟩,
   ⟨areaIndex (4,7,9),false,(449739/1000000)⟩, ⟨areaIndex (0,4,7),true,(168699/500000)⟩, ⟨areaIndex (0,3,4),true,(219139/500000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 53,[79, 0, 711, 5, 41],⟨areaIndex (2,4,9),true,(78687/500000)⟩⟩, .regular ⟨.polynomial 106,[44, 4, 51, 80, 42],⟨areaIndex (1,3,4),true,(87967/250000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 51, 732, 0, 699],⟨areaIndex (3,4,8),true,(9677/50000)⟩⟩, .regular ⟨.polynomial 117,[17, 706, 14, 2, 694],⟨areaIndex (2,3,4),true,(79981/500000)⟩⟩,
   .regular ⟨.polynomial 123,[5, 7, 11, 0, 43],⟨areaIndex (1,3,4),true,(353581/1000000)⟩⟩, .regular ⟨.polynomial 59,[7, 707, 733, 11, 37],⟨areaIndex (0,3,5),true,(38501/250000)⟩⟩,
   .regular ⟨.polynomial 15,[76, 712, 83, 720, 28],⟨areaIndex (1,2,7),true,(6511/31250)⟩⟩, .regular ⟨.polynomial 124,[17, 721, 24, 723, 33],⟨areaIndex (4,7,8),true,(55057/500000)⟩⟩,
   .regular ⟨.polynomial 99,[18, 29, 734, 75, 17],⟨areaIndex (0,2,7),true,(36553/250000)⟩⟩, .regular ⟨.polynomial 85,[22, 58, 739, 17, 45],⟨areaIndex (2,4,8),true,(323793/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[740, 14, 738, 0, 45],⟨areaIndex (4,5,8),true,(66583/500000)⟩⟩, .regular ⟨.polynomial 64,[12, 737, 10, 81, 732, 21, 23],⟨areaIndex (1,4,9),true,(556973/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(556973/1000000)⟩, ⟨areaIndex (4,5,8),true,(66583/500000)⟩, ⟨areaIndex (2,4,8),true,(323793/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(36553/250000)⟩, ⟨areaIndex (4,7,8),true,(55057/500000)⟩, ⟨areaIndex (1,2,7),true,(6511/31250)⟩,
   ⟨areaIndex (0,3,5),true,(38501/250000)⟩, ⟨areaIndex (1,3,4),true,(353581/1000000)⟩, ⟨areaIndex (2,3,4),true,(79981/500000)⟩,
   ⟨areaIndex (3,4,8),true,(9677/50000)⟩, ⟨areaIndex (1,3,4),true,(87967/250000)⟩, ⟨areaIndex (2,4,9),true,(78687/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 19,[6, 61, 714, 28, 740, 7, 700],⟨areaIndex (0,3,8),true,(166397/1000000)⟩⟩, .regular ⟨.polynomial 20,[27, 727, 743, 6, 26, 729, 31],⟨areaIndex (0,1,7),true,(30321/100000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 82, 17, 7, 20, 730, 53],⟨areaIndex (1,3,7),true,(207231/1000000)⟩⟩, .regular ⟨.polynomial 66,[20, 729, 4, 8, 19, 731, 33],⟨areaIndex (1,5,7),true,(6091/20000)⟩⟩,
   .regular ⟨.polynomial 125,[713, 36, 732, 31, 2, 12, 26],⟨areaIndex (1,2,3),false,(7607/15625)⟩⟩, .regular ⟨.polynomial 25,[33, 723, 66, 8, 747, 10, 53],⟨areaIndex (2,4,7),true,(73359/250000)⟩⟩,
   .regular ⟨.polynomial 94,[12, 724, 42, 41, 753, 22, 53],⟨areaIndex (3,5,7),true,(159739/1000000)⟩⟩, .regular ⟨.polynomial 112,[79, 8, 20, 747, 35, 23, 713],⟨areaIndex (1,5,8),true,(173591/500000)⟩⟩,
   .regular ⟨.polynomial 113,[63, 9, 16, 0, 21, 722, 52],⟨areaIndex (1,3,4),true,(89651/250000)⟩⟩, .regular ⟨.polynomial 69,[17, 50, 24, 727, 27, 13, 60],⟨areaIndex (3,7,8),true,(130251/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[64, 38, 716],⟨areaIndex (1,2,4),false,(172981/250000)⟩⟩, .regular ⟨.polynomial 119,[39, 714, 11],⟨areaIndex (0,1,9),true,(26001/62500)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(26001/62500)⟩, ⟨areaIndex (1,2,4),false,(172981/250000)⟩, ⟨areaIndex (3,7,8),true,(130251/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(89651/250000)⟩, ⟨areaIndex (1,5,8),true,(173591/500000)⟩, ⟨areaIndex (3,5,7),true,(159739/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(73359/250000)⟩, ⟨areaIndex (1,2,3),false,(7607/15625)⟩, ⟨areaIndex (1,5,7),true,(6091/20000)⟩,
   ⟨areaIndex (1,3,7),true,(207231/1000000)⟩, ⟨areaIndex (0,1,7),true,(30321/100000)⟩, ⟨areaIndex (0,3,8),true,(166397/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 120,[37, 754, 14],⟨areaIndex (0,2,4),true,(785821/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 42, 731],⟨areaIndex (0,2,8),true,(188493/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 756, 23],⟨areaIndex (0,3,4),true,(452937/1000000)⟩⟩, .regular ⟨.polynomial 72,[757, 44, 19],⟨areaIndex (0,4,7),true,(42611/125000)⟩⟩,
   .regular ⟨.polynomial 126,[71, 5, 66],⟨areaIndex (1,3,4),false,(661129/1000000)⟩⟩, .regular ⟨.polynomial 90,[37, 9, 61],⟨areaIndex (1,2,5),true,(365931/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[746, 744, 22],⟨areaIndex (1,4,8),true,(148057/500000)⟩⟩, .regular ⟨.polynomial 109,[68, 739, 12],⟨areaIndex (2,3,5),true,(489961/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 36, 21],⟨areaIndex (2,4,5),true,(765047/1000000)⟩⟩, .regular ⟨.polynomial 38,[30, 735, 22],⟨areaIndex (3,4,5),true,(209853/500000)⟩⟩,
   .regular ⟨.polynomial 77,[23, 26, 63],⟨areaIndex (4,5,7),true,(45671/125000)⟩⟩, .support 127 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [21, 47] ⟨areaIndex (0,1,2),true,(15637/50000)⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(15637/50000)⟩, ⟨areaIndex (4,5,7),true,(45671/125000)⟩, ⟨areaIndex (3,4,5),true,(209853/500000)⟩,
   ⟨areaIndex (2,4,5),true,(765047/1000000)⟩, ⟨areaIndex (2,3,5),true,(489961/1000000)⟩, ⟨areaIndex (1,4,8),true,(148057/500000)⟩,
   ⟨areaIndex (1,2,5),true,(365931/1000000)⟩, ⟨areaIndex (1,3,4),false,(661129/1000000)⟩, ⟨areaIndex (0,4,7),true,(42611/125000)⟩,
   ⟨areaIndex (0,3,4),true,(452937/1000000)⟩, ⟨areaIndex (0,2,8),true,(188493/500000)⟩, ⟨areaIndex (0,2,4),true,(785821/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 79,[0],⟨areaIndex (1,2,3),true,(15637/50000)⟩⟩, .regular ⟨.polynomial 79,[20],⟨areaIndex (0,1,2),false,(7607/15625)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,5),false,(290147/500000)⟩⟩, .regular ⟨.polynomial 41,[7],⟨areaIndex (3,4,5),false,(510039/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[36],⟨areaIndex (2,4,5),false,(420019/500000)⟩⟩, .regular ⟨.polynomial 42,[8],⟨areaIndex (2,3,4),false,(234953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[739, 11, 772, 61, 739],⟨areaIndex (0,1,8),false,(221311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[740, 12, 773, 62, 7, 737],⟨areaIndex (0,2,8),false,(434177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[741, 13, 774, 63, 20, 735],⟨areaIndex (0,8,9),false,(421863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[742, 14, 775, 64, 20, 46],⟨areaIndex (2,4,8),true,(328767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[743, 15, 776, 65, 48, 16, 5],⟨areaIndex (2,5,8),false,(35779/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[744, 16, 777, 66, 20, 26],⟨areaIndex (3,4,8),true,(201351/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(201351/1000000)⟩, ⟨areaIndex (2,5,8),false,(35779/100000)⟩, ⟨areaIndex (2,4,8),true,(328767/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(421863/1000000)⟩, ⟨areaIndex (0,2,8),false,(434177/1000000)⟩, ⟨areaIndex (0,1,8),false,(221311/500000)⟩,
   ⟨areaIndex (2,3,4),false,(234953/1000000)⟩, ⟨areaIndex (2,4,5),false,(420019/500000)⟩, ⟨areaIndex (3,4,5),false,(510039/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(290147/500000)⟩, ⟨areaIndex (0,1,2),false,(7607/15625)⟩, ⟨areaIndex (1,2,3),true,(15637/50000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[742, 2, 778, 22, 746, 11, 19],⟨areaIndex (1,3,8),false,(131891/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[5, 755, 66, 40, 11, 6],⟨areaIndex (0,1,7),false,(367673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 28, 764, 35, 793, 44, 778],⟨areaIndex (0,5,7),true,(101603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[739, 16, 35, 767, 14, 47, 19],⟨areaIndex (2,3,7),true,(258093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[740, 41, 32, 21, 15, 48, 20],⟨areaIndex (2,3,8),true,(293883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[14, 34, 761, 1, 12, 13],⟨areaIndex (4,5,7),false,(206767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[13, 19, 762, 36, 12, 15],⟨areaIndex (2,3,7),false,(72417/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[14, 44, 59, 9, 14],⟨areaIndex (2,4,8),false,(6231/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,7, false⟩,[15, 45, 60, 10, 38, 2],⟨areaIndex (4,7,8),false,(149797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[17, 46, 759, 9, 792, 29, 6],⟨areaIndex (0,7,8),true,(28319/200000)⟩⟩,
   .regular ⟨.polynomial 97,[49, 793, 6],⟨areaIndex (0,2,3),true,(99461/200000)⟩⟩, .regular ⟨.polynomial 3,[33, 789, 13],⟨areaIndex (0,2,4),true,(798753/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(798753/1000000)⟩, ⟨areaIndex (0,2,3),true,(99461/200000)⟩, ⟨areaIndex (0,7,8),true,(28319/200000)⟩,
   ⟨areaIndex (4,7,8),false,(149797/1000000)⟩, ⟨areaIndex (2,4,8),false,(6231/15625)⟩, ⟨areaIndex (2,3,7),false,(72417/250000)⟩,
   ⟨areaIndex (4,5,7),false,(206767/500000)⟩, ⟨areaIndex (2,3,8),true,(293883/1000000)⟩, ⟨areaIndex (2,3,7),true,(258093/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(101603/1000000)⟩, ⟨areaIndex (0,1,7),false,(367673/1000000)⟩, ⟨areaIndex (1,3,8),false,(131891/200000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 44,[51, 2, 766],⟨areaIndex (0,2,8),true,(380807/1000000)⟩⟩, .regular ⟨.polynomial 47,[791, 3, 53],⟨areaIndex (0,4,7),true,(344709/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[16, 66, 51],⟨areaIndex (2,4,5),true,(770021/1000000)⟩⟩, .regular ⟨.polynomial 92,[27, 791, 806, 2, 20],⟨areaIndex (0,2,5),true,(72861/500000)⟩⟩,
   .regular ⟨.polynomial 12,[28, 63, 4, 785, 41],⟨areaIndex (0,2,9),true,(178489/1000000)⟩⟩, .regular ⟨.polynomial 128,[759, 26, 1, 61, 2],⟨areaIndex (0,2,3),false,(158523/250000)⟩⟩,
   .regular ⟨.polynomial 129,[6, 777, 1, 62, 0],⟨areaIndex (2,4,9),true,(162177/1000000)⟩⟩, .regular ⟨.polynomial 93,[30, 4, 37, 63, 28],⟨areaIndex (1,2,4),true,(515861/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[38, 1, 789, 5, 45],⟨areaIndex (2,5,9),true,(37853/200000)⟩⟩, .regular ⟨.polynomial 53,[65, 0, 780, 6, 30],⟨areaIndex (2,4,9),true,(87789/500000)⟩⟩,
   .regular ⟨.polynomial 130,[10, 786, 8, 2, 767],⟨areaIndex (2,4,7),true,(75777/250000)⟩⟩, .regular ⟨.polynomial 131,[787, 777, 785, 0, 14],⟨areaIndex (1,2,7),true,(245919/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(245919/1000000)⟩, ⟨areaIndex (2,4,7),true,(75777/250000)⟩, ⟨areaIndex (2,4,9),true,(87789/500000)⟩,
   ⟨areaIndex (2,5,9),true,(37853/200000)⟩, ⟨areaIndex (1,2,4),true,(515861/1000000)⟩, ⟨areaIndex (2,4,9),true,(162177/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(158523/250000)⟩, ⟨areaIndex (0,2,9),true,(178489/1000000)⟩, ⟨areaIndex (0,2,5),true,(72861/500000)⟩,
   ⟨areaIndex (2,4,5),true,(770021/1000000)⟩, ⟨areaIndex (0,4,7),true,(344709/1000000)⟩, ⟨areaIndex (0,2,8),true,(380807/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 132,[11, 774, 800, 19, 25],⟨areaIndex (0,3,8),true,(175371/1000000)⟩⟩, .regular ⟨.polynomial 133,[776, 12, 3, 0, 784, 803, 28],⟨areaIndex (2,3,4),true,(177439/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 788, 804, 2, 13, 790, 24],⟨areaIndex (2,4,8),true,(360563/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 789, 805, 3, 14, 791, 19],⟨areaIndex (0,1,7),true,(166217/500000)⟩⟩,
   .regular ⟨.polynomial 125,[773, 21, 792, 17, 0, 2, 14],⟨areaIndex (1,2,3),false,(9841/25000)⟩⟩, .regular ⟨.polynomial 120,[771, 807, 2],⟨areaIndex (0,2,8),false,(214007/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 20, 784],⟨areaIndex (0,2,7),false,(193419/1000000)⟩⟩, .support 127 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [3, 0] ⟨areaIndex (0,1,2),true,(427791/1000000)⟩,
   .regular ⟨.polynomial 79,[0],⟨areaIndex (1,2,3),true,(427791/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(427791/1000000)⟩, ⟨areaIndex (0,1,2),true,(427791/1000000)⟩, ⟨areaIndex (0,2,7),false,(193419/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(214007/500000)⟩, ⟨areaIndex (1,2,3),false,(9841/25000)⟩, ⟨areaIndex (0,1,7),true,(166217/500000)⟩,
   ⟨areaIndex (2,4,8),true,(360563/1000000)⟩, ⟨areaIndex (2,3,4),true,(177439/1000000)⟩, ⟨areaIndex (0,3,8),true,(175371/1000000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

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
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (1,2,3)) (low := (427791/1000000))
    (high := (9841/25000)) hb64
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmpStage0
