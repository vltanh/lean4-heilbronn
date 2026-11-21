module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmppStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(71171/125000)⟩, ⟨areaIndex (1,4,9),false,(855357076369/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(151828516159/200000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(33031734023/40000000000)⟩,
   ⟨areaIndex (0,1,4),false,(831735745397/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(87759157513/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (71171/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147030451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (0,1,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 1 2 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 4 0 2 3 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 0 3 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 0 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 0 5 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 7 0 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 2 4 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 0 1 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 7 0 1 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 7 0 1 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,1,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((-1),[(1,8,9),(1,4,8)]), ((1023/1000),[(1,8,9)]), ((-1023/1000),[(1,4,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,5,8) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨0,1,5,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 1 2 4 5 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 4 2 3 5 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 8 2 3 4 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 0 9 1 4 7 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 1 7 0 2 4 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 1 7 2 3 4 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 1 8 0 3 7 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 3 1 4 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 4 7 2 3 5 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 4 8 2 3 5 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 8 2 3 4 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 7 9 0 1 4 5

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 8 9 0 1 4 5

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,1,2,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,4,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,2,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,3,7,8)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (1,4,7,8)

def clause79 : Clause := [(relation79.index facts false).getD []]

def terms80 : SignedPoly := [((1),[(2,4,7),(3,4,7)]), ((-1023/1000),[(2,4,7)]), ((1023/1000),[(2,3,7)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms81 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms82 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms83 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation84 : Relation := .fan (1,3,5) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (1,5,9) 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (4,5,9) 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨5,0,1,2,8⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨5,0,1,8,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 1 7 2 4 5 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 2 8 0 5 7 9

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 5 7 2 3 4 9

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .affine (1,2,5,8)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   clause80_holds S hs,
   clause81_holds S hs,
   clause82_holds S hs,
   clause83_holds S hs,
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 32],⟨areaIndex (0,7,8),false,(115943/500000)⟩⟩, .regular ⟨.polynomial 1,[13, 52, 34],⟨areaIndex (0,1,8),false,(57467/125000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 61, 53],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[68, 28, 65, 43, 11],⟨areaIndex (1,2,4),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 31, 62, 33, 14],⟨areaIndex (2,4,9),true,(54283/500000)⟩⟩, .regular ⟨.polynomial 5,[33, 24, 32, 25, 8],⟨areaIndex (3,5,9),true,(56757/500000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 39, 57, 2, 18],⟨areaIndex (2,4,8),true,(244589/1000000)⟩⟩, .regular ⟨.polynomial 7,[60, 40, 58, 42, 19],⟨areaIndex (4,5,8),true,(21759/200000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 24, 60, 30, 7],⟨areaIndex (2,4,7),true,(74597/500000)⟩⟩, .regular ⟨.polynomial 9,[64, 42, 60, 46, 7],⟨areaIndex (3,4,8),true,(112877/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 40, 55, 43, 8],⟨areaIndex (4,8,9),true,(112877/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 62, 34, 75, 52, 64, 20],⟨areaIndex (1,5,8),true,(258879/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(258879/1000000)⟩, ⟨areaIndex (4,8,9),true,(112877/1000000)⟩, ⟨areaIndex (3,4,8),true,(112877/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(74597/500000)⟩, ⟨areaIndex (4,5,8),true,(21759/200000)⟩, ⟨areaIndex (2,4,8),true,(244589/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(56757/500000)⟩, ⟨areaIndex (2,4,9),true,(54283/500000)⟩, ⟨areaIndex (1,2,4),true,(52731/500000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (0,1,8),false,(57467/125000)⟩, ⟨areaIndex (0,7,8),false,(115943/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 76, 66, 8, 70, 51, 22],⟨areaIndex (1,4,9),true,(64179/500000)⟩⟩, .regular ⟨.polynomial 13,[70, 46, 31, 77, 62, 52, 18],⟨areaIndex (0,3,8),true,(23631/200000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 1, 60, 49, 62, 48, 26],⟨areaIndex (5,7,9),true,(2047/20000)⟩⟩, .regular ⟨.polynomial 15,[64, 2, 29, 79, 63, 48, 20],⟨areaIndex (0,8,9),true,(23237/200000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 48, 67, 58, 75, 50, 13],⟨areaIndex (0,1,7),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 17,[43, 49, 9, 59, 40, 51, 14],⟨areaIndex (1,5,7),true,(24679/125000)⟩⟩,
   .regular ⟨.polynomial 18,[82, 41, 51, 79, 69, 61, 20],⟨areaIndex (0,1,8),true,(258879/1000000)⟩⟩, .regular ⟨.polynomial 19,[83, 43, 72, 61, 82, 10, 24],⟨areaIndex (0,2,7),true,(98761/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[84, 42, 53, 0, 71, 62, 18],⟨areaIndex (2,4,7),true,(219137/1000000)⟩⟩, .regular ⟨.polynomial 21,[33, 2, 72],⟨areaIndex (1,4,8),false,(479857/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 68, 53],⟨areaIndex (0,1,9),true,(380549/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 70, 45],⟨areaIndex (0,2,8),true,(284761/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(284761/1000000)⟩, ⟨areaIndex (0,1,9),true,(380549/1000000)⟩, ⟨areaIndex (1,4,8),false,(479857/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(219137/1000000)⟩, ⟨areaIndex (0,2,7),true,(98761/1000000)⟩, ⟨areaIndex (0,1,8),true,(258879/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(24679/125000)⟩, ⟨areaIndex (0,1,7),true,(194549/1000000)⟩, ⟨areaIndex (0,8,9),true,(23237/200000)⟩,
   ⟨areaIndex (5,7,9),true,(2047/20000)⟩, ⟨areaIndex (0,3,8),true,(23631/200000)⟩, ⟨areaIndex (1,4,9),true,(64179/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4, 70, 45],⟨areaIndex (0,2,9),true,(284761/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 76, 15],⟨areaIndex (0,3,4),true,(5063/15625)⟩⟩,
   .regular ⟨.polynomial 26,[77, 10, 15],⟨areaIndex (0,4,9),true,(161031/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 58, 12],⟨areaIndex (1,5,9),true,(196391/500000)⟩⟩,
   .regular ⟨.polynomial 28,[30, 21, 20],⟨areaIndex (2,5,8),false,(528193/1000000)⟩⟩, .regular ⟨.polynomial 28,[31, 52, 21],⟨areaIndex (2,4,8),false,(246891/500000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 48, 22],⟨areaIndex (3,4,5),true,(19667/62500)⟩⟩, .regular ⟨.polynomial 30,[23, 47, 46],⟨areaIndex (4,5,7),true,(58959/200000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 21, 46],⟨areaIndex (4,5,9),true,(19667/62500)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [74, 4] ⟨areaIndex (1,2,5),true,(134947/1000000)⟩,
   .support 33 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [75, 12] ⟨areaIndex (1,2,4),true,(148129/1000000)⟩, .support 34 ⟨areaIndex (1,8,9), areaIndex (1,4,8), areaIndex (1,4,9), (1023/1000)⟩ [65, 13] ⟨areaIndex (1,4,9),true,(148129/1000000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(148129/1000000)⟩, ⟨areaIndex (1,2,4),true,(148129/1000000)⟩, ⟨areaIndex (1,2,5),true,(134947/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(19667/62500)⟩, ⟨areaIndex (4,5,7),true,(58959/200000)⟩, ⟨areaIndex (3,4,5),true,(19667/62500)⟩,
   ⟨areaIndex (2,4,8),false,(246891/500000)⟩, ⟨areaIndex (2,5,8),false,(528193/1000000)⟩, ⟨areaIndex (1,5,9),true,(196391/500000)⟩,
   ⟨areaIndex (0,4,9),true,(161031/500000)⟩, ⟨areaIndex (0,3,4),true,(5063/15625)⟩, ⟨areaIndex (0,2,9),true,(284761/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[5],⟨areaIndex (2,3,5),false,(42833/62500)⟩⟩, .regular ⟨.polynomial 36,[63],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[50, 72, 90, 21, 13, 78, 33],⟨areaIndex (2,7,9),true,(59041/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[51, 72, 90, 20, 104, 48],⟨areaIndex (0,2,8),false,(476887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[52, 73, 91, 21, 103, 45],⟨areaIndex (1,5,8),false,(456089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[53, 74, 92, 22, 103, 6],⟨areaIndex (2,4,8),true,(3117/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[54, 75, 93, 23, 103, 8, 44],⟨areaIndex (2,5,8),false,(441/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[55, 76, 94, 24, 17, 82],⟨areaIndex (3,4,8),true,(62567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[56, 77, 95, 25, 17, 8],⟨areaIndex (4,8,9),true,(31149/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[56, 76, 91, 28, 31, 82, 62],⟨areaIndex (3,7,8),true,(5839/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,9, true⟩,[55, 4, 97, 22, 57, 86, 50],⟨areaIndex (1,8,9),false,(14939/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[55, 8, 93, 27, 104, 75, 41],⟨areaIndex (3,5,7),true,(69599/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(69599/500000)⟩, ⟨areaIndex (1,8,9),false,(14939/20000)⟩, ⟨areaIndex (3,7,8),true,(5839/50000)⟩,
   ⟨areaIndex (4,8,9),true,(31149/250000)⟩, ⟨areaIndex (3,4,8),true,(62567/500000)⟩, ⟨areaIndex (2,5,8),false,(441/1000)⟩,
   ⟨areaIndex (2,4,8),true,(3117/12500)⟩, ⟨areaIndex (1,5,8),false,(456089/1000000)⟩, ⟨areaIndex (0,2,8),false,(476887/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(59041/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(42833/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[56, 9, 94, 28, 97, 71, 62],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[54, 17, 31, 83, 93, 78, 77],⟨areaIndex (2,3,7),true,(33191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[55, 42, 38, 83, 86, 69, 44],⟨areaIndex (3,8,9),true,(24873/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[53, 19, 75, 30, 13, 52],⟨areaIndex (3,4,7),false,(8589/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[54, 44, 75, 10, 117, 116, 115],⟨areaIndex (0,1,8),true,(283203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[10, 4, 75, 77, 82, 22, 9],⟨areaIndex (3,4,7),true,(20153/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 5, 76, 78, 81, 48, 3],⟨areaIndex (3,7,9),true,(19739/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[12, 6, 77, 79, 50, 22, 10],⟨areaIndex (4,7,9),true,(155411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[57, 48, 74, 12, 112, 108, 106],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[58, 49, 75, 13, 111, 30, 105],⟨areaIndex (0,8,9),true,(5179/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[59, 50, 76, 14, 3, 2, 43],⟨areaIndex (7,8,9),true,(108509/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 91],⟨areaIndex (0,1,4),true,(180617/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(180617/250000)⟩, ⟨areaIndex (7,8,9),true,(108509/1000000)⟩, ⟨areaIndex (0,8,9),true,(5179/40000)⟩,
   ⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (4,7,9),true,(155411/1000000)⟩, ⟨areaIndex (3,7,9),true,(19739/200000)⟩,
   ⟨areaIndex (3,4,7),true,(20153/125000)⟩, ⟨areaIndex (0,1,8),true,(283203/1000000)⟩, ⟨areaIndex (3,4,7),false,(8589/20000)⟩,
   ⟨areaIndex (3,8,9),true,(24873/250000)⟩, ⟨areaIndex (2,3,7),true,(33191/250000)⟩, ⟨areaIndex (5,7,8),true,(4717/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[92, 11],⟨areaIndex (1,4,5),true,(28711/40000)⟩⟩, .regular ⟨.polynomial 1,[73, 8, 112],⟨areaIndex (1,4,8),false,(455533/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[42, 118, 12],⟨areaIndex (0,2,3),true,(12981/40000)⟩⟩, .regular ⟨.polynomial 39,[43, 6, 85],⟨areaIndex (0,2,8),true,(314379/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[44, 110, 25],⟨areaIndex (0,2,9),true,(309843/1000000)⟩⟩, .regular ⟨.polynomial 41,[51, 116, 21],⟨areaIndex (0,3,4),true,(336289/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[104, 98, 20],⟨areaIndex (1,3,8),true,(15139/50000)⟩⟩, .regular ⟨.polynomial 43,[99, 98, 8],⟨areaIndex (1,8,9),true,(294509/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[92, 90, 19],⟨areaIndex (2,5,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 45,[93, 30, 54],⟨areaIndex (2,5,9),true,(39179/125000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 88, 62],⟨areaIndex (3,4,5),true,(326929/1000000)⟩⟩, .regular ⟨.polynomial 47,[63, 87, 22],⟨areaIndex (4,5,7),true,(7993/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(7993/25000)⟩, ⟨areaIndex (3,4,5),true,(326929/1000000)⟩, ⟨areaIndex (2,5,9),true,(39179/125000)⟩,
   ⟨areaIndex (2,5,8),true,(12157/40000)⟩, ⟨areaIndex (1,8,9),true,(294509/1000000)⟩, ⟨areaIndex (1,3,8),true,(15139/50000)⟩,
   ⟨areaIndex (0,3,4),true,(336289/1000000)⟩, ⟨areaIndex (0,2,9),true,(309843/1000000)⟩, ⟨areaIndex (0,2,8),true,(314379/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(12981/40000)⟩, ⟨areaIndex (1,4,8),false,(455533/1000000)⟩, ⟨areaIndex (1,4,5),true,(28711/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[135, 14, 49, 121, 70],⟨areaIndex (0,5,9),true,(25793/250000)⟩⟩, .regular ⟨.polynomial 49,[13, 105, 20, 107, 11],⟨areaIndex (0,1,7),true,(102657/500000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 106, 108, 62, 12],⟨areaIndex (1,5,7),true,(19939/100000)⟩⟩, .regular ⟨.polynomial 51,[104, 5, 102, 101, 38],⟨areaIndex (2,4,9),true,(148337/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 95, 10, 103, 38],⟨areaIndex (0,3,9),true,(40167/200000)⟩⟩, .regular ⟨.polynomial 5,[105, 96, 104, 6, 39],⟨areaIndex (3,5,9),true,(225781/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[131, 111, 129, 17, 90],⟨areaIndex (4,5,8),true,(111453/1000000)⟩⟩, .regular ⟨.polynomial 53,[141, 98, 13, 3, 86],⟨areaIndex (2,3,4),true,(130009/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[45, 9, 19, 0, 82],⟨areaIndex (1,3,4),true,(32157/200000)⟩⟩, .regular ⟨.polynomial 55,[107, 100, 5, 10, 81],⟨areaIndex (2,3,4),true,(133761/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[143, 100, 131, 110, 39],⟨areaIndex (0,3,5),true,(26833/250000)⟩⟩, .regular ⟨.polynomial 57,[109, 5, 13, 12, 46],⟨areaIndex (4,5,9),true,(378157/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(378157/1000000)⟩, ⟨areaIndex (0,3,5),true,(26833/250000)⟩, ⟨areaIndex (2,3,4),true,(133761/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32157/200000)⟩, ⟨areaIndex (2,3,4),true,(130009/1000000)⟩, ⟨areaIndex (4,5,8),true,(111453/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(225781/1000000)⟩, ⟨areaIndex (0,3,9),true,(40167/200000)⟩, ⟨areaIndex (2,4,9),true,(148337/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(19939/100000)⟩, ⟨areaIndex (0,1,7),true,(102657/500000)⟩, ⟨areaIndex (0,5,9),true,(25793/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 58,[10, 106, 64, 116, 83],⟨areaIndex (1,2,7),true,(3811/31250)⟩⟩, .regular ⟨.polynomial 9,[71, 118, 136, 18, 83],⟨areaIndex (3,4,8),true,(66477/500000)⟩⟩,
   .regular ⟨.polynomial 59,[33, 104, 135, 19, 45],⟨areaIndex (0,3,8),true,(59743/500000)⟩⟩, .regular ⟨.polynomial 60,[128, 8, 120, 18, 46],⟨areaIndex (2,4,8),true,(15881/62500)⟩⟩,
   .regular ⟨.polynomial 61,[9, 153, 19, 28, 0, 151, 90],⟨areaIndex (0,1,8),true,(143817/500000)⟩⟩, .regular ⟨.polynomial 11,[55, 140, 20, 29, 130, 142, 98],⟨areaIndex (1,5,8),true,(14637/50000)⟩⟩,
   .regular ⟨.polynomial 62,[12, 152, 20, 24, 117, 143, 53],⟨areaIndex (0,4,9),true,(197529/500000)⟩⟩, .regular ⟨.polynomial 63,[110, 27, 15, 4, 118, 142, 53],⟨areaIndex (0,8,9),true,(181733/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[126, 0, 124, 1, 125, 138, 103],⟨areaIndex (4,7,8),true,(48189/500000)⟩⟩, .regular ⟨.polynomial 13,[10, 126, 111, 33, 142, 12, 98],⟨areaIndex (0,3,8),true,(25429/200000)⟩⟩,
   .regular ⟨.polynomial 16,[156, 126, 145, 9, 30, 128, 64],⟨areaIndex (0,1,7),true,(212889/1000000)⟩⟩, .regular ⟨.polynomial 65,[19, 0, 4, 10, 30, 129, 104],⟨areaIndex (1,7,9),true,(123157/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(123157/1000000)⟩, ⟨areaIndex (0,1,7),true,(212889/1000000)⟩, ⟨areaIndex (0,3,8),true,(25429/200000)⟩,
   ⟨areaIndex (4,7,8),true,(48189/500000)⟩, ⟨areaIndex (0,8,9),true,(181733/1000000)⟩, ⟨areaIndex (0,4,9),true,(197529/500000)⟩,
   ⟨areaIndex (1,5,8),true,(14637/50000)⟩, ⟨areaIndex (0,1,8),true,(143817/500000)⟩, ⟨areaIndex (2,4,8),true,(15881/62500)⟩,
   ⟨areaIndex (0,3,8),true,(59743/500000)⟩, ⟨areaIndex (3,4,8),true,(66477/500000)⟩, ⟨areaIndex (1,2,7),true,(3811/31250)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 66,[14, 21, 25, 11, 124, 130, 98],⟨areaIndex (1,3,7),true,(119359/1000000)⟩⟩, .regular ⟨.polynomial 17,[123, 129, 18, 12, 28, 131, 67],⟨areaIndex (1,5,7),true,(215477/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[43, 9, 144, 31, 21, 130, 51],⟨areaIndex (0,3,7),true,(25177/250000)⟩⟩, .regular ⟨.polynomial 68,[38, 126, 15, 143, 71, 17, 62],⟨areaIndex (1,4,9),true,(225381/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 31, 133, 161, 151, 66, 102],⟨areaIndex (0,1,8),true,(14637/50000)⟩⟩, .regular ⟨.polynomial 19,[41, 125, 154, 16, 164, 80, 106],⟨areaIndex (0,2,7),true,(112197/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[42, 124, 135, 0, 153, 17, 100],⟨areaIndex (2,4,7),true,(119453/500000)⟩⟩, .regular ⟨.polynomial 69,[25, 0, 33, 49, 130, 31, 66],⟨areaIndex (4,7,9),true,(195829/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[26, 16, 34, 18, 131, 25, 67],⟨areaIndex (4,8,9),true,(79821/500000)⟩⟩, .regular ⟨.polynomial 71,[124, 36, 29, 123, 132, 26, 67],⟨areaIndex (5,8,9),true,(6853/40000)⟩⟩,
   .regular ⟨.polynomial 72,[45, 152, 159, 10, 169, 2, 118],⟨areaIndex (5,7,9),true,(28981/250000)⟩⟩, .regular ⟨.polynomial 73,[47, 1, 160, 39, 170, 2, 112],⟨areaIndex (0,8,9),true,(188313/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(188313/1000000)⟩, ⟨areaIndex (5,7,9),true,(28981/250000)⟩, ⟨areaIndex (5,8,9),true,(6853/40000)⟩,
   ⟨areaIndex (4,8,9),true,(79821/500000)⟩, ⟨areaIndex (4,7,9),true,(195829/1000000)⟩, ⟨areaIndex (2,4,7),true,(119453/500000)⟩,
   ⟨areaIndex (0,2,7),true,(112197/1000000)⟩, ⟨areaIndex (0,1,8),true,(14637/50000)⟩, ⟨areaIndex (1,4,9),true,(225381/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(25177/250000)⟩, ⟨areaIndex (1,5,7),true,(215477/1000000)⟩, ⟨areaIndex (1,3,7),true,(119359/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 74,[7, 68, 149],⟨areaIndex (0,1,2),true,(94853/1000000)⟩⟩, .regular ⟨.polynomial 21,[121, 8, 160],⟨areaIndex (1,4,8),false,(111499/250000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 156, 14],⟨areaIndex (0,1,9),true,(214523/500000)⟩⟩, .regular ⟨.polynomial 23,[9, 54, 133],⟨areaIndex (0,2,8),true,(65563/200000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 158, 73],⟨areaIndex (0,2,9),true,(323279/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 164, 27],⟨areaIndex (0,3,4),true,(353099/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[165, 57, 21],⟨areaIndex (0,4,7),true,(77999/250000)⟩⟩, .regular ⟨.polynomial 26,[166, 7, 10],⟨areaIndex (0,4,9),true,(88191/200000)⟩⟩,
   .regular ⟨.polynomial 76,[31, 148, 138],⟨areaIndex (1,2,8),true,(19247/62500)⟩⟩, .regular ⟨.polynomial 77,[20, 19, 69],⟨areaIndex (1,3,5),true,(237017/500000)⟩⟩,
   .regular ⟨.polynomial 78,[21, 150, 72],⟨areaIndex (1,3,8),true,(329139/1000000)⟩⟩, .regular ⟨.polynomial 79,[153, 151, 26],⟨areaIndex (1,4,8),true,(141189/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(141189/500000)⟩, ⟨areaIndex (1,3,8),true,(329139/1000000)⟩, ⟨areaIndex (1,3,5),true,(237017/500000)⟩,
   ⟨areaIndex (1,2,8),true,(19247/62500)⟩, ⟨areaIndex (0,4,9),true,(88191/200000)⟩, ⟨areaIndex (0,4,7),true,(77999/250000)⟩,
   ⟨areaIndex (0,3,4),true,(353099/1000000)⟩, ⟨areaIndex (0,2,9),true,(323279/1000000)⟩, ⟨areaIndex (0,2,8),true,(65563/200000)⟩,
   ⟨areaIndex (0,1,9),true,(214523/500000)⟩, ⟨areaIndex (1,4,8),false,(111499/250000)⟩, ⟨areaIndex (0,1,2),true,(94853/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[22, 24, 13],⟨areaIndex (1,5,9),true,(227279/500000)⟩⟩, .regular ⟨.polynomial 29,[35, 139, 42],⟨areaIndex (3,4,5),true,(337407/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[43, 17, 16],⟨areaIndex (4,5,9),true,(22121/50000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [6, 80] ⟨areaIndex (1,2,5),true,(87599/500000)⟩,
   .support 33 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [7, 14] ⟨areaIndex (1,2,4),true,(86847/500000)⟩, .support 80 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [22, 73] ⟨areaIndex (2,3,7),true,(69307/500000)⟩,
   .regular ⟨.polynomial 81,[17],⟨areaIndex (1,2,3),true,(94853/1000000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,3,5),false,(662593/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[46],⟨areaIndex (2,4,5),false,(866239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[141, 163, 14, 34, 16, 169, 53],⟨areaIndex (2,7,9),true,(8307/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[142, 10, 181, 29, 142],⟨areaIndex (0,1,8),false,(228179/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[143, 11, 182, 30, 22, 140],⟨areaIndex (0,2,8),false,(473099/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(473099/1000000)⟩, ⟨areaIndex (0,1,8),false,(228179/500000)⟩, ⟨areaIndex (2,7,9),true,(8307/62500)⟩,
   ⟨areaIndex (2,4,5),false,(866239/1000000)⟩, ⟨areaIndex (2,3,5),false,(662593/1000000)⟩, ⟨areaIndex (1,2,3),true,(94853/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(69307/500000)⟩, ⟨areaIndex (1,2,4),true,(86847/500000)⟩, ⟨areaIndex (1,2,5),true,(87599/500000)⟩,
   ⟨areaIndex (4,5,9),true,(22121/50000)⟩, ⟨areaIndex (3,4,5),true,(337407/1000000)⟩, ⟨areaIndex (1,5,9),true,(227279/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[144, 12, 183, 31, 21, 139],⟨areaIndex (0,8,9),false,(217471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[145, 13, 184, 32, 196, 138],⟨areaIndex (1,5,8),false,(452131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[146, 14, 185, 33, 196, 9],⟨areaIndex (2,4,8),true,(255037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[147, 15, 186, 34, 196, 11, 6],⟨areaIndex (2,5,8),false,(212063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[148, 16, 187, 35, 23, 176, 60],⟨areaIndex (2,8,9),true,(190657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[149, 17, 188, 36, 23, 56],⟨areaIndex (3,4,8),true,(2154/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[150, 18, 189, 37, 61, 174, 157],⟨areaIndex (3,8,9),true,(12961/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[151, 19, 190, 38, 192, 78],⟨areaIndex (4,5,8),true,(111831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[152, 20, 191, 39, 24, 40],⟨areaIndex (4,8,9),true,(174907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[153, 21, 192, 40, 68, 20, 141],⟨areaIndex (5,8,9),false,(188911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[153, 46, 188, 47, 59, 24, 64],⟨areaIndex (3,5,7),true,(35833/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[154, 47, 189, 48, 49, 24, 4],⟨areaIndex (3,7,8),true,(2352/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(2352/15625)⟩, ⟨areaIndex (3,5,7),true,(35833/200000)⟩, ⟨areaIndex (5,8,9),false,(188911/500000)⟩,
   ⟨areaIndex (4,8,9),true,(174907/1000000)⟩, ⟨areaIndex (4,5,8),true,(111831/1000000)⟩, ⟨areaIndex (3,8,9),true,(12961/100000)⟩,
   ⟨areaIndex (3,4,8),true,(2154/15625)⟩, ⟨areaIndex (2,8,9),true,(190657/1000000)⟩, ⟨areaIndex (2,5,8),false,(212063/500000)⟩,
   ⟨areaIndex (2,4,8),true,(255037/1000000)⟩, ⟨areaIndex (1,5,8),false,(452131/1000000)⟩, ⟨areaIndex (0,8,9),false,(217471/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[155, 48, 190, 49, 193, 54, 38],⟨areaIndex (5,7,8),true,(67843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[154, 10, 196, 33, 158, 18, 151],⟨areaIndex (1,3,8),false,(730961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[155, 11, 197, 34, 158, 21],⟨areaIndex (1,4,8),false,(416389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 3, 179, 50, 210, 64, 196],⟨areaIndex (0,5,7),true,(94823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[153, 8, 58, 28, 184, 167, 70],⟨areaIndex (3,8,9),true,(135531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,8, false⟩,[2, 56, 181, 183, 18, 200],⟨areaIndex (0,7,8),false,(231733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,5, true⟩,[3, 57, 182, 184, 89, 60],⟨areaIndex (1,5,7),true,(225697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[22, 11, 82, 16, 42, 91, 214],⟨areaIndex (0,1,8),true,(314091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[23, 12, 83, 17, 23],⟨areaIndex (2,4,8),false,(450483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[17, 8, 175, 177, 25, 171],⟨areaIndex (3,5,7),false,(175811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[18, 9, 176, 178, 181, 76, 5],⟨areaIndex (3,7,9),true,(131441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[19, 10, 177, 179, 79, 32, 14],⟨areaIndex (4,7,9),true,(27331/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(27331/125000)⟩, ⟨areaIndex (3,7,9),true,(131441/1000000)⟩, ⟨areaIndex (3,5,7),false,(175811/500000)⟩,
   ⟨areaIndex (2,4,8),false,(450483/1000000)⟩, ⟨areaIndex (0,1,8),true,(314091/1000000)⟩, ⟨areaIndex (1,5,7),true,(225697/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(231733/1000000)⟩, ⟨areaIndex (3,8,9),true,(135531/1000000)⟩, ⟨areaIndex (0,5,7),true,(94823/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(416389/1000000)⟩, ⟨areaIndex (1,3,8),false,(730961/1000000)⟩, ⟨areaIndex (5,7,8),true,(67843/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[157, 16, 174, 18, 1, 0, 49],⟨areaIndex (7,8,9),true,(33813/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[157, 51, 16, 17, 42, 9, 203],⟨areaIndex (0,7,8),true,(5511/40000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 190],⟨areaIndex (0,1,4),true,(5901/8000)⟩⟩, .regular ⟨.polynomial 82,[181, 66],⟨areaIndex (0,2,4),true,(174057/250000)⟩⟩,
   .regular ⟨.polynomial 37,[192, 15],⟨areaIndex (1,4,5),true,(45971/62500)⟩⟩, .regular ⟨.polynomial 83,[183, 68],⟨areaIndex (2,4,5),true,(174057/250000)⟩⟩,
   .regular ⟨.polynomial 38,[60, 63, 36],⟨areaIndex (0,2,3),true,(351519/1000000)⟩⟩, .regular ⟨.polynomial 39,[61, 5, 185],⟨areaIndex (0,2,8),true,(85743/250000)⟩⟩,
   .regular ⟨.polynomial 41,[70, 215, 26],⟨areaIndex (0,3,4),true,(358001/1000000)⟩⟩, .regular ⟨.polynomial 84,[68, 14, 22],⟨areaIndex (1,3,5),true,(524221/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[69, 198, 22],⟨areaIndex (1,3,8),true,(362887/1000000)⟩⟩, .regular ⟨.polynomial 85,[16, 71, 60],⟨areaIndex (1,5,9),true,(232389/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(232389/500000)⟩, ⟨areaIndex (1,3,8),true,(362887/1000000)⟩, ⟨areaIndex (1,3,5),true,(524221/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(358001/1000000)⟩, ⟨areaIndex (0,2,8),true,(85743/250000)⟩, ⟨areaIndex (0,2,3),true,(351519/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(174057/250000)⟩, ⟨areaIndex (1,4,5),true,(45971/62500)⟩, ⟨areaIndex (0,2,4),true,(174057/250000)⟩,
   ⟨areaIndex (0,1,4),true,(5901/8000)⟩, ⟨areaIndex (0,7,8),true,(5511/40000)⟩, ⟨areaIndex (7,8,9),true,(33813/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 43,[200, 72, 11],⟨areaIndex (1,8,9),true,(351409/1000000)⟩⟩, .regular ⟨.polynomial 44,[193, 191, 24],⟨areaIndex (2,5,8),true,(160843/500000)⟩⟩,
   .regular ⟨.polynomial 45,[194, 40, 63],⟨areaIndex (2,5,9),true,(85459/250000)⟩⟩, .regular ⟨.polynomial 46,[33, 189, 31],⟨areaIndex (3,4,5),true,(342687/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[32, 79, 27],⟨areaIndex (4,5,7),true,(68779/200000)⟩⟩, .regular ⟨.polynomial 86,[33, 32, 67],⟨areaIndex (4,5,9),true,(458063/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 206, 22, 208, 27],⟨areaIndex (0,1,7),true,(234899/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 207, 209, 85, 28],⟨areaIndex (1,5,7),true,(7177/31250)⟩⟩,
   .regular ⟨.polynomial 51,[94, 5, 203, 14, 48],⟨areaIndex (2,4,9),true,(166729/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 196, 12, 204, 139],⟨areaIndex (0,3,9),true,(107819/500000)⟩⟩,
   .regular ⟨.polynomial 87,[51, 100, 12, 205, 50],⟨areaIndex (1,3,9),true,(105899/1000000)⟩⟩, .regular ⟨.polynomial 7,[232, 59, 230, 18, 191],⟨areaIndex (4,5,8),true,(113817/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(113817/1000000)⟩, ⟨areaIndex (1,3,9),true,(105899/1000000)⟩, ⟨areaIndex (0,3,9),true,(107819/500000)⟩,
   ⟨areaIndex (2,4,9),true,(166729/1000000)⟩, ⟨areaIndex (1,5,7),true,(7177/31250)⟩, ⟨areaIndex (0,1,7),true,(234899/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(458063/1000000)⟩, ⟨areaIndex (4,5,7),true,(68779/200000)⟩, ⟨areaIndex (3,4,5),true,(342687/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(85459/250000)⟩, ⟨areaIndex (2,5,8),true,(160843/500000)⟩, ⟨areaIndex (1,8,9),true,(351409/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 88,[243, 10, 229, 56, 46],⟨areaIndex (0,2,5),true,(20441/200000)⟩⟩, .regular ⟨.polynomial 89,[244, 75, 230, 13, 47],⟨areaIndex (0,5,9),true,(130841/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[58, 2, 21, 12, 53],⟨areaIndex (1,5,8),true,(296167/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 205, 81, 215, 33],⟨areaIndex (1,2,7),true,(139297/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[32, 202, 233, 17, 50],⟨areaIndex (0,3,8),true,(139249/1000000)⟩⟩, .regular ⟨.polynomial 91,[236, 2, 234, 65, 54],⟨areaIndex (4,5,8),true,(1179/10000)⟩⟩,
   .regular ⟨.polynomial 60,[69, 0, 66, 16, 52],⟨areaIndex (2,4,8),true,(281211/1000000)⟩⟩, .regular ⟨.polynomial 92,[20, 1, 67, 205, 53],⟨areaIndex (3,4,8),true,(152711/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[68, 43, 220, 2, 54],⟨areaIndex (4,7,8),true,(108993/1000000)⟩⟩, .regular ⟨.polynomial 94,[69, 83, 20, 3, 55],⟨areaIndex (4,8,9),true,(49659/250000)⟩⟩,
   .regular ⟨.polynomial 11,[66, 241, 20, 31, 73, 243, 199],⟨areaIndex (1,5,8),true,(160063/500000)⟩⟩, .regular ⟨.polynomial 63,[210, 27, 14, 6, 218, 242, 58],⟨areaIndex (2,3,4),true,(146599/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(146599/1000000)⟩, ⟨areaIndex (1,5,8),true,(160063/500000)⟩, ⟨areaIndex (4,8,9),true,(49659/250000)⟩,
   ⟨areaIndex (4,7,8),true,(108993/1000000)⟩, ⟨areaIndex (3,4,8),true,(152711/1000000)⟩, ⟨areaIndex (2,4,8),true,(281211/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(1179/10000)⟩, ⟨areaIndex (0,3,8),true,(139249/1000000)⟩, ⟨areaIndex (1,2,7),true,(139297/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(296167/1000000)⟩, ⟨areaIndex (0,5,9),true,(130841/1000000)⟩, ⟨areaIndex (0,2,5),true,(20441/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[32, 224, 243, 8, 28, 226, 39],⟨areaIndex (0,1,7),true,(121647/500000)⟩⟩, .regular ⟨.polynomial 66,[1, 17, 21, 9, 221, 227, 64],⟨areaIndex (1,3,7),true,(17329/125000)⟩⟩,
   .regular ⟨.polynomial 17,[32, 226, 8, 10, 24, 228, 41],⟨areaIndex (1,5,7),true,(1233/5000)⟩⟩, .regular ⟨.polynomial 95,[21, 11, 24, 229, 18, 0, 66],⟨areaIndex (1,7,9),true,(157823/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[35, 223, 22, 69, 28, 4, 68],⟨areaIndex (1,4,9),true,(67911/250000)⟩⟩, .regular ⟨.polynomial 18,[38, 27, 77, 16, 248, 73, 68],⟨areaIndex (0,1,8),true,(6521/20000)⟩⟩,
   .regular ⟨.polynomial 19,[39, 222, 251, 14, 261, 95, 203],⟨areaIndex (0,2,7),true,(117711/1000000)⟩⟩, .regular ⟨.polynomial 20,[40, 221, 79, 0, 250, 15, 68],⟨areaIndex (2,4,7),true,(12577/50000)⟩⟩,
   .regular ⟨.polynomial 96,[52, 63, 246, 30, 18, 222, 68],⟨areaIndex (5,7,9),true,(127169/1000000)⟩⟩, .regular ⟨.polynomial 97,[9, 0, 220, 225, 228, 28, 47],⟨areaIndex (2,4,9),true,(168573/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[221, 32, 0, 220, 229, 16, 60],⟨areaIndex (2,3,4),true,(2339/15625)⟩⟩, .regular ⟨.polynomial 71,[222, 33, 1, 221, 230, 17, 165],⟨areaIndex (5,8,9),true,(2888/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(2888/15625)⟩, ⟨areaIndex (2,3,4),true,(2339/15625)⟩, ⟨areaIndex (2,4,9),true,(168573/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(127169/1000000)⟩, ⟨areaIndex (2,4,7),true,(12577/50000)⟩, ⟨areaIndex (0,2,7),true,(117711/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(6521/20000)⟩, ⟨areaIndex (1,4,9),true,(67911/250000)⟩, ⟨areaIndex (1,7,9),true,(157823/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(1233/5000)⟩, ⟨areaIndex (1,3,7),true,(17329/125000)⟩, ⟨areaIndex (0,1,7),true,(121647/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 73,[45, 0, 257, 35, 267, 14, 209],⟨areaIndex (0,8,9),true,(53169/250000)⟩⟩, .regular ⟨.polynomial 74,[7, 73, 88],⟨areaIndex (0,1,2),true,(160903/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[218, 8, 257],⟨areaIndex (1,4,8),false,(206343/500000)⟩⟩, .regular ⟨.polynomial 22,[14, 253, 11],⟨areaIndex (0,1,9),true,(494117/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 50, 230],⟨areaIndex (0,2,8),true,(174243/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 255, 79],⟨areaIndex (0,2,9),true,(343623/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[261, 52, 21],⟨areaIndex (0,4,7),true,(42471/125000)⟩⟩, .regular ⟨.polynomial 26,[262, 6, 21],⟨areaIndex (0,4,9),true,(63039/125000)⟩⟩,
   .regular ⟨.polynomial 98,[95, 21, 76],⟨areaIndex (1,2,5),true,(12747/62500)⟩⟩, .regular ⟨.polynomial 76,[29, 245, 235],⟨areaIndex (1,2,8),true,(325297/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[20, 246, 70],⟨areaIndex (1,3,8),true,(4777/12500)⟩⟩, .regular ⟨.polynomial 79,[249, 247, 26],⟨areaIndex (1,4,8),true,(294993/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(294993/1000000)⟩, ⟨areaIndex (1,3,8),true,(4777/12500)⟩, ⟨areaIndex (1,2,8),true,(325297/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(12747/62500)⟩, ⟨areaIndex (0,4,9),true,(63039/125000)⟩, ⟨areaIndex (0,4,7),true,(42471/125000)⟩,
   ⟨areaIndex (0,2,9),true,(343623/1000000)⟩, ⟨areaIndex (0,2,8),true,(174243/500000)⟩, ⟨areaIndex (0,1,9),true,(494117/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(206343/500000)⟩, ⟨areaIndex (0,1,2),true,(160903/1000000)⟩, ⟨areaIndex (0,8,9),true,(53169/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[21, 20, 15],⟨areaIndex (1,5,9),true,(66449/125000)⟩⟩, .regular ⟨.polynomial 28,[30, 47, 31],⟨areaIndex (2,4,5),true,(720797/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[30, 236, 32],⟨areaIndex (3,4,5),true,(363611/1000000)⟩⟩, .support 33 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [5, 12] ⟨areaIndex (1,2,4),true,(194069/1000000)⟩,
   .regular ⟨.polynomial 35,[1],⟨areaIndex (2,3,5),false,(636389/1000000)⟩⟩, .regular ⟨.polynomial 36,[18],⟨areaIndex (2,4,5),false,(13286/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[234, 256, 11, 29, 12, 262, 20],⟨areaIndex (2,7,9),true,(143129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[235, 7, 274, 25, 235],⟨areaIndex (0,1,8),false,(443743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[236, 8, 275, 26, 18, 233],⟨areaIndex (0,2,8),false,(452343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[237, 9, 276, 27, 17, 232],⟨areaIndex (0,8,9),false,(414317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[238, 10, 277, 28, 289, 231],⟨areaIndex (1,5,8),false,(8747/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[239, 11, 278, 29, 46, 14, 5],⟨areaIndex (2,5,8),false,(98649/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(98649/250000)⟩, ⟨areaIndex (1,5,8),false,(8747/20000)⟩, ⟨areaIndex (0,8,9),false,(414317/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(452343/1000000)⟩, ⟨areaIndex (0,1,8),false,(443743/1000000)⟩, ⟨areaIndex (2,7,9),true,(143129/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(13286/15625)⟩, ⟨areaIndex (2,3,5),false,(636389/1000000)⟩, ⟨areaIndex (1,2,4),true,(194069/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(363611/1000000)⟩, ⟨areaIndex (2,4,5),true,(720797/1000000)⟩, ⟨areaIndex (1,5,9),true,(66449/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[240, 12, 279, 30, 18, 268, 26],⟨areaIndex (2,8,9),true,(105757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[241, 13, 280, 31, 51, 50, 248],⟨areaIndex (3,8,9),true,(68969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[242, 14, 281, 32, 18, 33],⟨areaIndex (4,8,9),true,(104619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[243, 15, 282, 33, 49, 14, 231],⟨areaIndex (5,8,9),false,(345013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[243, 36, 278, 39, 47, 17, 2],⟨areaIndex (3,7,8),true,(41423/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[244, 37, 279, 40, 282, 42, 29],⟨areaIndex (5,7,8),true,(72817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[243, 47, 285, 25, 246, 14],⟨areaIndex (1,4,8),false,(394737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,9, true⟩,[244, 48, 286, 26, 246, 275, 239],⟨areaIndex (1,8,9),false,(372941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,5, true⟩,[1, 47, 268, 270, 75, 45],⟨areaIndex (1,5,7),true,(248713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[1, 80, 41, 269, 300, 286, 55],⟨areaIndex (0,5,7),true,(48859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 52, 68, 51, 32, 79, 301],⟨areaIndex (0,1,8),true,(21643/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[17, 53, 69, 52, 17],⟨areaIndex (2,4,8),false,(205359/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(205359/500000)⟩, ⟨areaIndex (0,1,8),true,(21643/62500)⟩, ⟨areaIndex (0,5,7),true,(48859/500000)⟩,
   ⟨areaIndex (1,5,7),true,(248713/1000000)⟩, ⟨areaIndex (1,8,9),false,(372941/500000)⟩, ⟨areaIndex (1,4,8),false,(394737/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(72817/500000)⟩, ⟨areaIndex (3,7,8),true,(41423/250000)⟩, ⟨areaIndex (5,8,9),false,(345013/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(104619/500000)⟩, ⟨areaIndex (3,8,9),true,(68969/500000)⟩, ⟨areaIndex (2,8,9),true,(105757/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[12, 6, 262, 264, 19, 258],⟨areaIndex (3,5,7),false,(314497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[13, 7, 263, 265, 1, 55],⟨areaIndex (4,7,8),false,(47333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[242, 38, 11, 56, 31, 4, 288],⟨areaIndex (0,7,8),true,(7407/50000)⟩⟩, .regular ⟨.polynomial 0,[0, 275],⟨areaIndex (0,1,4),true,(74799/100000)⟩⟩,
   .regular ⟨.polynomial 39,[45, 1, 266],⟨areaIndex (0,2,8),true,(358851/1000000)⟩⟩, .regular ⟨.polynomial 42,[51, 277, 12],⟨areaIndex (1,3,8),true,(99331/250000)⟩⟩,
   .regular ⟨.polynomial 85,[9, 50, 45],⟨areaIndex (1,5,9),true,(106741/200000)⟩⟩, .regular ⟨.polynomial 44,[271, 269, 13],⟨areaIndex (2,5,8),true,(165817/500000)⟩⟩,
   .regular ⟨.polynomial 45,[272, 25, 47],⟨areaIndex (2,5,9),true,(181649/500000)⟩⟩, .regular ⟨.polynomial 47,[63, 60, 15],⟨areaIndex (4,5,7),true,(372527/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[47, 1, 277, 32, 29],⟨areaIndex (2,4,9),true,(23849/125000)⟩⟩, .regular ⟨.polynomial 88,[314, 3, 300, 38, 24],⟨areaIndex (0,2,5),true,(113889/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(113889/1000000)⟩, ⟨areaIndex (2,4,9),true,(23849/125000)⟩, ⟨areaIndex (4,5,7),true,(372527/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(181649/500000)⟩, ⟨areaIndex (2,5,8),true,(165817/500000)⟩, ⟨areaIndex (1,5,9),true,(106741/200000)⟩,
   ⟨areaIndex (1,3,8),true,(99331/250000)⟩, ⟨areaIndex (0,2,8),true,(358851/1000000)⟩, ⟨areaIndex (0,1,4),true,(74799/100000)⟩,
   ⟨areaIndex (0,7,8),true,(7407/50000)⟩, ⟨areaIndex (4,7,8),false,(47333/250000)⟩, ⟨areaIndex (3,5,7),false,(314497/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 89,[315, 48, 301, 5, 25],⟨areaIndex (0,5,9),true,(19099/125000)⟩⟩, .regular ⟨.polynomial 99,[287, 275, 285, 53, 11],⟨areaIndex (1,2,7),true,(84619/500000)⟩⟩,
   .regular ⟨.polynomial 100,[9, 38, 305, 40, 30],⟨areaIndex (2,4,8),true,(153367/500000)⟩⟩, .regular ⟨.polynomial 59,[16, 273, 304, 9, 28],⟨areaIndex (0,3,8),true,(39531/250000)⟩⟩,
   .regular ⟨.polynomial 101,[307, 8, 305, 1, 31],⟨areaIndex (4,5,8),true,(65623/500000)⟩⟩, .regular ⟨.polynomial 60,[43, 0, 41, 9, 30],⟨areaIndex (2,4,8),true,(321307/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[42, 24, 290, 1, 31],⟨areaIndex (4,7,8),true,(63069/500000)⟩⟩, .regular ⟨.polynomial 63,[278, 14, 8, 3, 286, 310, 33],⟨areaIndex (2,3,4),true,(1089/6250)⟩⟩,
   .regular ⟨.polynomial 18,[16, 12, 44, 8, 311, 47, 38],⟨areaIndex (0,1,8),true,(353547/1000000)⟩⟩, .regular ⟨.polynomial 96,[23, 32, 307, 13, 8, 283, 36],⟨areaIndex (5,7,9),true,(18161/125000)⟩⟩,
   .regular ⟨.polynomial 97,[2, 0, 281, 286, 289, 12, 21],⟨areaIndex (2,4,9),true,(109077/500000)⟩⟩, .regular ⟨.polynomial 71,[282, 15, 0, 281, 290, 6, 31],⟨areaIndex (2,3,4),true,(22947/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(22947/125000)⟩, ⟨areaIndex (2,4,9),true,(109077/500000)⟩, ⟨areaIndex (5,7,9),true,(18161/125000)⟩,
   ⟨areaIndex (0,1,8),true,(353547/1000000)⟩, ⟨areaIndex (2,3,4),true,(1089/6250)⟩, ⟨areaIndex (4,7,8),true,(63069/500000)⟩,
   ⟨areaIndex (2,4,8),true,(321307/1000000)⟩, ⟨areaIndex (4,5,8),true,(65623/500000)⟩, ⟨areaIndex (0,3,8),true,(39531/250000)⟩,
   ⟨areaIndex (2,4,8),true,(153367/500000)⟩, ⟨areaIndex (1,2,7),true,(84619/500000)⟩, ⟨areaIndex (0,5,9),true,(19099/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 76,[10, 296, 286],⟨areaIndex (1,2,8),true,(177619/500000)⟩⟩, .regular ⟨.polynomial 79,[299, 297, 6],⟨areaIndex (1,4,8),true,(156069/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,5),false,(102053/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[279, 1, 318, 6, 330, 272],⟨areaIndex (1,5,8),false,(20863/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(20863/50000)⟩, ⟨areaIndex (2,4,5),false,(102053/125000)⟩, ⟨areaIndex (1,4,8),true,(156069/500000)⟩,
   ⟨areaIndex (1,2,8),true,(177619/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def zeroTest : BaryTest := ⟨(2,4,5), 8,1,8, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (2,4,5),false,(102053/125000)⟩, ⟨areaIndex (4,5,8),true,(65623/500000)⟩, ⟨areaIndex (2,5,8),true,(165817/500000)⟩,
   ⟨areaIndex (2,4,8),true,(321307/1000000)⟩, ⟨areaIndex (1,2,8),true,(177619/500000)⟩, ⟨areaIndex (1,4,8),true,(156069/500000)⟩,
   ⟨areaIndex (1,5,8),false,(20863/50000)⟩]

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
  have hsub : zeroInputs.all (state22.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-1870979/583160000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmppStage0
