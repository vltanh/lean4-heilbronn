module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(179769/250000)), ((212863/1000000),(380877/500000)), ((223461/1000000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(148353/250000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,5,9),false,(53046829/62500000)⟩,
   ⟨areaIndex (2,4,9),false,(39301429133/50000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(42096079/62500000)⟩,
   ⟨areaIndex (0,2,8),false,(408960161/500000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩,
   ⟨areaIndex (0,1,4),false,(10002339/12500000)⟩, ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (53046829/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (39301429133/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (42096079/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (408960161/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442486661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (10002339/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (415356701/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 7 3 4 5 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 7 0 2 4 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 1 4 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 2 4 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 8 0 4 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 8 0 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (4,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,1,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,4,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,5,8) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,4,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,5,8) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (2,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,7,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 1 3 4 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 9 1 3 5 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 9 2 3 5 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 0 3 4 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 7 0 1 2 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .fan (0,1,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 4 9 0 1 3 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 51, 19],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[71, 57, 70, 62, 14],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 53, 61, 58, 11],⟨areaIndex (0,4,7),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 3,[48, 27, 47, 29, 4],⟨areaIndex (1,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 28, 40, 30, 5],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 5,[70, 23, 61, 37, 8],⟨areaIndex (0,4,8),true,(115121/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 25, 57, 33, 5],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 38, 63, 53, 12],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩,
   .regular ⟨.polynomial 8,[36, 59, 29, 67, 33, 63, 7],⟨areaIndex (3,5,9),true,(119147/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 76, 65, 57, 1, 51, 22],⟨areaIndex (1,7,9),true,(22727/200000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 49, 38, 58, 46, 52, 14],⟨areaIndex (1,3,7),true,(51373/500000)⟩⟩, .regular ⟨.polynomial 11,[52, 2, 29, 55, 51, 35, 12],⟨areaIndex (1,8,9),true,(32409/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(32409/250000)⟩, ⟨areaIndex (1,3,7),true,(51373/500000)⟩, ⟨areaIndex (1,7,9),true,(22727/200000)⟩,
   ⟨areaIndex (3,5,9),true,(119147/1000000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩,
   ⟨areaIndex (0,4,8),true,(115121/1000000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (1,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (0,4,7),true,(114959/1000000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 3, 30, 48, 43, 36, 13],⟨areaIndex (2,8,9),true,(32409/250000)⟩⟩, .regular ⟨.polynomial 13,[70, 36, 66, 39, 69, 37, 13],⟨areaIndex (0,3,8),true,(117313/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 68, 70, 38, 72, 36, 24],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩, .regular ⟨.polynomial 15,[78, 12, 48],⟨areaIndex (0,2,4),true,(300959/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 10, 42],⟨areaIndex (0,3,4),true,(162717/500000)⟩⟩, .regular ⟨.polynomial 17,[76, 68, 10],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 59, 44],⟨areaIndex (1,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 19,[60, 7, 37],⟨areaIndex (1,4,9),true,(78909/250000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 10, 37],⟨areaIndex (1,5,9),true,(59927/200000)⟩⟩, .regular ⟨.polynomial 21,[16, 53, 47],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 9, 40],⟨areaIndex (2,4,9),true,(78909/250000)⟩⟩, .regular ⟨.polynomial 23,[45, 41, 8],⟨areaIndex (4,5,9),true,(37849/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(37849/125000)⟩, ⟨areaIndex (2,4,9),true,(78909/250000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (1,5,9),true,(59927/200000)⟩, ⟨areaIndex (1,4,9),true,(78909/250000)⟩, ⟨areaIndex (1,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,4),true,(162717/500000)⟩, ⟨areaIndex (0,2,4),true,(300959/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(14599/125000)⟩, ⟨areaIndex (0,3,8),true,(117313/1000000)⟩, ⟨areaIndex (2,8,9),true,(32409/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 25,[60],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[43, 16, 86, 94, 81, 65, 51],⟨areaIndex (5,7,8),true,(113823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[43, 70, 25, 95, 90, 75, 60],⟨areaIndex (2,7,8),true,(114617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[41, 0, 81, 92, 11, 64, 52],⟨areaIndex (3,7,9),true,(120343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[39, 0, 81, 89, 13, 86],⟨areaIndex (0,4,7),true,(24089/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[40, 1, 82, 90, 88, 59, 7],⟨areaIndex (4,5,7),true,(69881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[41, 2, 83, 91, 40, 57],⟨areaIndex (4,7,9),false,(330587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[40, 50, 84, 88, 19, 57, 56],⟨areaIndex (3,7,8),true,(95569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[40, 2, 73, 76, 84, 12, 70],⟨areaIndex (2,3,7),true,(29711/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[41, 3, 74, 77, 81, 12, 64],⟨areaIndex (2,7,9),true,(34027/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(34027/250000)⟩, ⟨areaIndex (2,3,7),true,(29711/200000)⟩, ⟨areaIndex (3,7,8),true,(95569/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(330587/500000)⟩, ⟨areaIndex (4,5,7),true,(69881/500000)⟩, ⟨areaIndex (0,4,7),true,(24089/200000)⟩,
   ⟨areaIndex (3,7,9),true,(120343/1000000)⟩, ⟨areaIndex (2,7,8),true,(114617/1000000)⟩, ⟨areaIndex (5,7,8),true,(113823/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[9, 62, 68, 31, 11, 10],⟨areaIndex (2,5,8),false,(625289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[40, 55, 24, 69, 50, 48],⟨areaIndex (0,2,8),false,(376329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[41, 56, 25, 70, 22, 94],⟨areaIndex (0,4,8),true,(117719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[42, 57, 26, 71, 87, 81, 29],⟨areaIndex (1,7,8),true,(95441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 12, 11, 70, 110, 108, 106],⟨areaIndex (0,1,7),true,(15083/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[42, 63, 65, 67, 100, 10, 96],⟨areaIndex (0,7,8),true,(9737/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[43, 64, 66, 68, 23, 86],⟨areaIndex (1,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[44, 65, 67, 69, 86, 23, 22],⟨areaIndex (1,8,9),true,(32271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[45, 66, 68, 70, 19, 18],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[46, 67, 69, 71, 80, 22, 74],⟨areaIndex (2,8,9),true,(158069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[47, 68, 70, 72, 16, 65, 63],⟨areaIndex (7,8,9),true,(31743/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[14, 0, 65, 67, 104, 102, 100],⟨areaIndex (0,5,8),true,(59581/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(59581/500000)⟩, ⟨areaIndex (7,8,9),true,(31743/250000)⟩, ⟨areaIndex (2,8,9),true,(158069/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(301689/500000)⟩, ⟨areaIndex (1,8,9),true,(32271/200000)⟩, ⟨areaIndex (1,3,8),true,(28369/250000)⟩,
   ⟨areaIndex (0,7,8),true,(9737/100000)⟩, ⟨areaIndex (0,1,7),true,(15083/125000)⟩, ⟨areaIndex (1,7,8),true,(95441/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(117719/1000000)⟩, ⟨areaIndex (0,2,8),false,(376329/500000)⟩, ⟨areaIndex (2,5,8),false,(625289/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[6, 68],⟨areaIndex (0,4,9),true,(34861/50000)⟩⟩, .regular ⟨.polynomial 27,[8, 18, 91],⟨areaIndex (0,1,4),true,(334109/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 8, 10],⟨areaIndex (0,1,8),true,(12539/40000)⟩⟩, .regular ⟨.polynomial 29,[114, 110, 16],⟨areaIndex (0,2,3),true,(66911/200000)⟩⟩,
   .regular ⟨.polynomial 30,[115, 21, 85],⟨areaIndex (0,2,4),true,(61289/200000)⟩⟩, .regular ⟨.polynomial 31,[116, 11, 24],⟨areaIndex (0,2,8),true,(304987/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[40, 15, 80],⟨areaIndex (0,3,4),true,(10251/31250)⟩⟩, .regular ⟨.polynomial 33,[114, 106, 25],⟨areaIndex (0,3,9),true,(306343/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 97, 82],⟨areaIndex (1,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 35,[99, 96, 25],⟨areaIndex (1,4,5),true,(162881/500000)⟩⟩,
   .regular ⟨.polynomial 36,[99, 14, 76],⟨areaIndex (1,4,9),true,(69471/200000)⟩⟩, .regular ⟨.polynomial 37,[98, 19, 31],⟨areaIndex (1,5,8),true,(37783/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(37783/125000)⟩, ⟨areaIndex (1,4,9),true,(69471/200000)⟩, ⟨areaIndex (1,4,5),true,(162881/500000)⟩,
   ⟨areaIndex (1,3,4),true,(74869/250000)⟩, ⟨areaIndex (0,3,9),true,(306343/1000000)⟩, ⟨areaIndex (0,3,4),true,(10251/31250)⟩,
   ⟨areaIndex (0,2,8),true,(304987/1000000)⟩, ⟨areaIndex (0,2,4),true,(61289/200000)⟩, ⟨areaIndex (0,2,3),true,(66911/200000)⟩,
   ⟨areaIndex (0,1,8),true,(12539/40000)⟩, ⟨areaIndex (0,1,4),true,(334109/1000000)⟩, ⟨areaIndex (0,4,9),true,(34861/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[93, 90, 28],⟨areaIndex (2,4,5),true,(162881/500000)⟩⟩, .regular ⟨.polynomial 39,[93, 15, 79],⟨areaIndex (2,4,9),true,(344069/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[92, 33, 34],⟨areaIndex (2,5,8),true,(2009/6250)⟩⟩, .regular ⟨.polynomial 41,[93, 27, 80],⟨areaIndex (2,5,9),true,(80527/250000)⟩⟩,
   .regular ⟨.polynomial 42,[90, 30, 84],⟨areaIndex (3,4,7),true,(281569/1000000)⟩⟩, .regular ⟨.polynomial 43,[85, 83, 18],⟨areaIndex (4,7,9),true,(78243/250000)⟩⟩,
   .regular ⟨.polynomial 1,[136, 17, 16, 58, 79],⟨areaIndex (0,1,9),true,(113039/1000000)⟩⟩, .regular ⟨.polynomial 2,[12, 118, 126, 18, 76],⟨areaIndex (0,4,7),true,(121133/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 86, 19, 100, 71],⟨areaIndex (0,4,8),true,(118749/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 7, 20, 115, 74],⟨areaIndex (0,2,9),true,(57997/500000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 29, 21, 118, 0, 112, 83],⟨areaIndex (1,7,9),true,(132881/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 101, 6, 120, 113, 107, 45],⟨areaIndex (1,3,7),true,(131831/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(131831/1000000)⟩, ⟨areaIndex (1,7,9),true,(132881/1000000)⟩, ⟨areaIndex (0,2,9),true,(57997/500000)⟩,
   ⟨areaIndex (0,4,8),true,(118749/1000000)⟩, ⟨areaIndex (0,4,7),true,(121133/1000000)⟩, ⟨areaIndex (0,1,9),true,(113039/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(78243/250000)⟩, ⟨areaIndex (3,4,7),true,(281569/1000000)⟩, ⟨areaIndex (2,5,9),true,(80527/250000)⟩,
   ⟨areaIndex (2,5,8),true,(2009/6250)⟩, ⟨areaIndex (2,4,9),true,(344069/1000000)⟩, ⟨areaIndex (2,4,5),true,(162881/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[129, 95, 125, 98, 23, 96, 72],⟨areaIndex (0,3,8),true,(117667/1000000)⟩⟩, .regular ⟨.polynomial 45,[117, 91, 97, 14, 13, 98, 73],⟨areaIndex (1,3,8),true,(117267/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[110, 92, 98, 12, 11, 99, 74],⟨areaIndex (2,3,8),true,(14877/125000)⟩⟩, .regular ⟨.polynomial 15,[138, 7, 108],⟨areaIndex (0,2,4),true,(307133/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 7, 102],⟨areaIndex (0,3,4),true,(41177/125000)⟩⟩, .regular ⟨.polynomial 18,[3, 118, 103],⟨areaIndex (1,3,4),true,(303267/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[117, 7, 95],⟨areaIndex (1,5,9),true,(318881/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 111, 105],⟨areaIndex (2,3,4),true,(38127/125000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (2,4,5),false,(86873/125000)⟩⟩, .regular ⟨.polynomial 25,[20],⟨areaIndex (2,3,4),false,(337119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[98, 10, 141, 41, 139, 24, 110],⟨areaIndex (4,5,7),true,(5843/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[98, 125, 15, 42, 31, 133, 3],⟨areaIndex (2,3,7),true,(30609/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(30609/200000)⟩, ⟨areaIndex (4,5,7),true,(5843/40000)⟩, ⟨areaIndex (2,3,4),false,(337119/500000)⟩,
   ⟨areaIndex (2,4,5),false,(86873/125000)⟩, ⟨areaIndex (2,3,4),true,(38127/125000)⟩, ⟨areaIndex (1,5,9),true,(318881/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(303267/1000000)⟩, ⟨areaIndex (0,3,4),true,(41177/125000)⟩, ⟨areaIndex (0,2,4),true,(307133/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(14877/125000)⟩, ⟨areaIndex (1,3,8),true,(117267/1000000)⟩, ⟨areaIndex (0,3,8),true,(117667/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[99, 126, 16, 43, 30, 131, 116],⟨areaIndex (2,7,8),true,(117637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[99, 1, 144, 148, 37, 22, 109],⟨areaIndex (5,7,8),true,(12153/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[48, 1, 44, 149, 30, 121, 109],⟨areaIndex (3,7,9),true,(15793/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[96, 0, 138, 146, 10, 38],⟨areaIndex (0,4,7),true,(7581/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[94, 5, 127, 130, 134, 26, 24],⟨areaIndex (2,7,9),true,(28731/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 115, 121, 14, 137, 17, 131],⟨areaIndex (1,7,8),true,(24589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[93, 108, 44, 122, 14, 41],⟨areaIndex (0,4,8),true,(118831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[46, 5, 6, 121, 161, 159, 40],⟨areaIndex (0,1,7),true,(63491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[47, 6, 7, 122, 11, 124],⟨areaIndex (2,4,7),false,(8671/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[95, 110, 4, 123, 18, 117, 116],⟨areaIndex (3,7,8),true,(1917/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[95, 116, 118, 120, 153, 6, 149],⟨areaIndex (0,7,8),true,(19501/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[96, 117, 119, 121, 138, 36, 16],⟨areaIndex (1,8,9),true,(169471/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(169471/1000000)⟩, ⟨areaIndex (0,7,8),true,(19501/200000)⟩, ⟨areaIndex (3,7,8),true,(1917/20000)⟩,
   ⟨areaIndex (2,4,7),false,(8671/20000)⟩, ⟨areaIndex (0,1,7),true,(63491/500000)⟩, ⟨areaIndex (0,4,8),true,(118831/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24589/250000)⟩, ⟨areaIndex (2,7,9),true,(28731/200000)⟩, ⟨areaIndex (0,4,7),true,(7581/62500)⟩,
   ⟨areaIndex (3,7,9),true,(15793/125000)⟩, ⟨areaIndex (5,7,8),true,(12153/100000)⟩, ⟨areaIndex (2,7,8),true,(117637/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[97, 118, 120, 122, 71, 15],⟨areaIndex (2,5,8),false,(9407/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[98, 119, 121, 123, 132, 35, 33],⟨areaIndex (2,8,9),true,(169461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[99, 120, 122, 124, 11, 32, 115],⟨areaIndex (7,8,9),true,(133337/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 119],⟨areaIndex (0,4,9),true,(139471/200000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 12, 142],⟨areaIndex (0,1,4),true,(170639/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 6, 11],⟨areaIndex (0,1,8),true,(322843/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[165, 161, 18],⟨areaIndex (0,2,3),true,(67809/200000)⟩⟩, .regular ⟨.polynomial 31,[166, 8, 18],⟨areaIndex (0,2,8),true,(154071/500000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 13, 130],⟨areaIndex (0,3,4),true,(164749/500000)⟩⟩, .regular ⟨.polynomial 33,[164, 156, 18],⟨areaIndex (0,3,9),true,(39043/125000)⟩⟩,
   .regular ⟨.polynomial 35,[148, 145, 23],⟨areaIndex (1,4,5),true,(13283/40000)⟩⟩, .regular ⟨.polynomial 36,[148, 11, 125],⟨areaIndex (1,4,9),true,(355471/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(355471/1000000)⟩, ⟨areaIndex (1,4,5),true,(13283/40000)⟩, ⟨areaIndex (0,3,9),true,(39043/125000)⟩,
   ⟨areaIndex (0,3,4),true,(164749/500000)⟩, ⟨areaIndex (0,2,8),true,(154071/500000)⟩, ⟨areaIndex (0,2,3),true,(67809/200000)⟩,
   ⟨areaIndex (0,1,8),true,(322843/1000000)⟩, ⟨areaIndex (0,1,4),true,(170639/500000)⟩, ⟨areaIndex (0,4,9),true,(139471/200000)⟩,
   ⟨areaIndex (7,8,9),true,(133337/1000000)⟩, ⟨areaIndex (2,8,9),true,(169461/1000000)⟩, ⟨areaIndex (2,5,8),false,(9407/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[147, 18, 22],⟨areaIndex (1,5,8),true,(156443/500000)⟩⟩, .regular ⟨.polynomial 38,[142, 139, 26],⟨areaIndex (2,4,5),true,(13283/40000)⟩⟩,
   .regular ⟨.polynomial 39,[142, 12, 128],⟨areaIndex (2,4,9),true,(355461/1000000)⟩⟩, .regular ⟨.polynomial 40,[141, 26, 25],⟨areaIndex (2,5,8),true,(332167/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[142, 23, 129],⟨areaIndex (2,5,9),true,(65931/200000)⟩⟩, .regular ⟨.polynomial 42,[139, 19, 133],⟨areaIndex (3,4,7),true,(5637/20000)⟩⟩,
   .regular ⟨.polynomial 43,[134, 132, 15],⟨areaIndex (4,7,9),true,(319337/1000000)⟩⟩, .regular ⟨.polynomial 1,[185, 15, 14, 45, 128],⟨areaIndex (0,1,9),true,(118469/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 5, 16, 162, 121],⟨areaIndex (0,2,9),true,(59803/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 25, 17, 165, 0, 159, 130],⟨areaIndex (1,7,9),true,(137383/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 148, 4, 182, 177, 8, 93],⟨areaIndex (0,4,7),true,(121689/1000000)⟩⟩, .regular ⟨.polynomial 44,[41, 149, 5, 168, 161, 155, 38],⟨areaIndex (1,3,7),true,(3349/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(3349/25000)⟩, ⟨areaIndex (0,4,7),true,(121689/1000000)⟩, ⟨areaIndex (1,7,9),true,(137383/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(59803/500000)⟩, ⟨areaIndex (0,1,9),true,(118469/1000000)⟩, ⟨areaIndex (4,7,9),true,(319337/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(5637/20000)⟩, ⟨areaIndex (2,5,9),true,(65931/200000)⟩, ⟨areaIndex (2,5,8),true,(332167/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(355461/1000000)⟩, ⟨areaIndex (2,4,5),true,(13283/40000)⟩, ⟨areaIndex (1,5,8),true,(156443/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[177, 143, 173, 146, 20, 144, 120],⟨areaIndex (0,3,8),true,(58841/500000)⟩⟩, .regular ⟨.polynomial 48,[191, 6, 167, 2, 4, 163, 28],⟨areaIndex (0,1,9),true,(6013/50000)⟩⟩,
   .regular ⟨.polynomial 45,[166, 140, 146, 14, 13, 147, 122],⟨areaIndex (1,3,8),true,(119329/1000000)⟩⟩, .regular ⟨.polynomial 46,[159, 141, 147, 12, 11, 148, 123],⟨areaIndex (2,3,8),true,(2429/20000)⟩⟩,
   .regular ⟨.polynomial 15,[187, 5, 157],⟨areaIndex (0,2,4),true,(307689/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 166, 151],⟨areaIndex (1,3,4),true,(305329/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[165, 8, 143],⟨areaIndex (1,5,9),true,(323383/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 159, 153],⟨areaIndex (2,3,4),true,(6149/20000)⟩⟩,
   .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [14, 46] ⟨areaIndex (2,4,7),true,(12011/125000)⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(13851/20000)⟩⟩,
   .regular ⟨.polynomial 25,[20],⟨areaIndex (2,3,4),false,(26717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[147, 11, 190, 39, 188, 24, 159],⟨areaIndex (4,5,7),true,(37049/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(37049/250000)⟩, ⟨areaIndex (2,3,4),false,(26717/40000)⟩, ⟨areaIndex (2,4,5),false,(13851/20000)⟩,
   ⟨areaIndex (2,4,7),true,(12011/125000)⟩, ⟨areaIndex (2,3,4),true,(6149/20000)⟩, ⟨areaIndex (1,5,9),true,(323383/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(305329/1000000)⟩, ⟨areaIndex (0,2,4),true,(307689/1000000)⟩, ⟨areaIndex (2,3,8),true,(2429/20000)⟩,
   ⟨areaIndex (1,3,8),true,(119329/1000000)⟩, ⟨areaIndex (0,1,9),true,(6013/50000)⟩, ⟨areaIndex (0,3,8),true,(58841/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[147, 174, 13, 40, 29, 182, 4],⟨areaIndex (2,3,7),true,(155627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[148, 175, 14, 41, 29, 180, 165],⟨areaIndex (2,7,8),true,(29501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[148, 1, 193, 197, 86, 22, 158],⟨areaIndex (5,7,8),true,(61367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[97, 1, 40, 198, 29, 170, 158],⟨areaIndex (3,7,9),true,(127389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[142, 4, 175, 178, 183, 168, 24],⟨areaIndex (2,7,8),true,(11823/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[143, 5, 176, 179, 183, 26, 24],⟨areaIndex (2,7,9),true,(145653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 164, 170, 14, 186, 18, 180],⟨areaIndex (1,7,8),true,(98703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[142, 157, 41, 171, 14, 39],⟨areaIndex (0,4,8),true,(118913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[43, 5, 3, 170, 210, 208, 38],⟨areaIndex (0,1,7),true,(16063/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[44, 6, 4, 171, 11, 173],⟨areaIndex (2,4,7),false,(430021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[144, 159, 4, 172, 18, 166, 165],⟨areaIndex (3,7,8),true,(96117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[144, 165, 167, 169, 202, 24, 198],⟨areaIndex (0,7,8),true,(3049/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(3049/31250)⟩, ⟨areaIndex (3,7,8),true,(96117/1000000)⟩, ⟨areaIndex (2,4,7),false,(430021/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(16063/125000)⟩, ⟨areaIndex (0,4,8),true,(118913/1000000)⟩, ⟨areaIndex (1,7,8),true,(98703/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(145653/1000000)⟩, ⟨areaIndex (2,7,8),true,(11823/100000)⟩, ⟨areaIndex (3,7,9),true,(127389/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(61367/500000)⟩, ⟨areaIndex (2,7,8),true,(29501/250000)⟩, ⟨areaIndex (2,3,7),true,(155627/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[145, 166, 168, 170, 187, 36, 17],⟨areaIndex (1,8,9),true,(4287/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[146, 167, 169, 171, 120, 15],⟨areaIndex (2,5,8),false,(30083/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[147, 168, 170, 172, 181, 35, 33],⟨areaIndex (2,8,9),true,(172477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[148, 169, 171, 173, 11, 32, 164],⟨areaIndex (7,8,9),true,(134517/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 168],⟨areaIndex (0,4,9),true,(348709/500000)⟩⟩, .regular ⟨.polynomial 28,[8, 5, 10],⟨areaIndex (0,1,8),true,(12991/40000)⟩⟩,
   .regular ⟨.polynomial 29,[213, 209, 17],⟨areaIndex (0,2,3),true,(341627/1000000)⟩⟩, .regular ⟨.polynomial 32,[30, 11, 177],⟨areaIndex (0,3,4),true,(65919/200000)⟩⟩,
   .regular ⟨.polynomial 33,[211, 203, 16],⟨areaIndex (0,3,9),true,(313389/1000000)⟩⟩, .regular ⟨.polynomial 35,[195, 192, 21],⟨areaIndex (1,4,5),true,(83549/250000)⟩⟩,
   .regular ⟨.polynomial 36,[195, 9, 172],⟨areaIndex (1,4,9),true,(8937/25000)⟩⟩, .regular ⟨.polynomial 37,[194, 16, 20],⟨areaIndex (1,5,8),true,(314437/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(314437/1000000)⟩, ⟨areaIndex (1,4,9),true,(8937/25000)⟩, ⟨areaIndex (1,4,5),true,(83549/250000)⟩,
   ⟨areaIndex (0,3,9),true,(313389/1000000)⟩, ⟨areaIndex (0,3,4),true,(65919/200000)⟩, ⟨areaIndex (0,2,3),true,(341627/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(12991/40000)⟩, ⟨areaIndex (0,4,9),true,(348709/500000)⟩, ⟨areaIndex (7,8,9),true,(134517/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(172477/1000000)⟩, ⟨areaIndex (2,5,8),false,(30083/50000)⟩, ⟨areaIndex (1,8,9),true,(4287/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[27, 186, 24],⟨areaIndex (2,4,5),true,(84321/250000)⟩⟩, .regular ⟨.polynomial 39,[189, 10, 175],⟨areaIndex (2,4,9),true,(358477/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[188, 21, 23],⟨areaIndex (2,5,8),true,(83491/250000)⟩⟩, .regular ⟨.polynomial 41,[189, 21, 176],⟨areaIndex (2,5,9),true,(331653/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[186, 17, 180],⟨areaIndex (3,4,7),true,(282117/1000000)⟩⟩, .regular ⟨.polynomial 43,[181, 179, 13],⟨areaIndex (4,7,9),true,(320517/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[40, 4, 13, 208, 167],⟨areaIndex (0,2,9),true,(12073/100000)⟩⟩, .regular ⟨.polynomial 9,[5, 22, 14, 211, 0, 205, 176],⟨areaIndex (1,7,9),true,(69281/500000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 194, 3, 228, 223, 7, 139],⟨areaIndex (0,4,7),true,(15301/125000)⟩⟩, .regular ⟨.polynomial 44,[39, 195, 4, 214, 207, 201, 35],⟨areaIndex (1,3,7),true,(16843/125000)⟩⟩,
   .regular ⟨.polynomial 13,[223, 189, 219, 192, 17, 190, 166],⟨areaIndex (0,3,8),true,(117689/1000000)⟩⟩, .regular ⟨.polynomial 48,[237, 5, 213, 2, 4, 209, 25],⟨areaIndex (0,1,9),true,(1219/10000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(1219/10000)⟩, ⟨areaIndex (0,3,8),true,(117689/1000000)⟩, ⟨areaIndex (1,3,7),true,(16843/125000)⟩,
   ⟨areaIndex (0,4,7),true,(15301/125000)⟩, ⟨areaIndex (1,7,9),true,(69281/500000)⟩, ⟨areaIndex (0,2,9),true,(12073/100000)⟩,
   ⟨areaIndex (4,7,9),true,(320517/1000000)⟩, ⟨areaIndex (3,4,7),true,(282117/1000000)⟩, ⟨areaIndex (2,5,9),true,(331653/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(83491/250000)⟩, ⟨areaIndex (2,4,9),true,(358477/1000000)⟩, ⟨areaIndex (2,4,5),true,(84321/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[212, 186, 192, 13, 12, 193, 168],⟨areaIndex (1,3,8),true,(119721/1000000)⟩⟩, .regular ⟨.polynomial 46,[205, 187, 193, 11, 10, 194, 169],⟨areaIndex (2,3,8),true,(121979/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[233, 5, 41],⟨areaIndex (0,2,4),true,(38937/125000)⟩⟩, .regular ⟨.polynomial 18,[2, 212, 197],⟨areaIndex (1,3,4),true,(305721/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[211, 8, 189],⟨areaIndex (1,5,9),true,(162281/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 205, 199],⟨areaIndex (2,3,4),true,(307979/1000000)⟩⟩,
   .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 43] ⟨areaIndex (2,4,7),true,(306/3125)⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(692021/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19],⟨areaIndex (2,3,4),false,(165679/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[193, 11, 236, 36, 234, 23, 205],⟨areaIndex (4,5,7),true,(74387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[193, 220, 13, 37, 27, 228, 4],⟨areaIndex (2,3,7),true,(7821/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[193, 0, 238, 242, 131, 20, 203],⟨areaIndex (5,7,8),true,(61473/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(61473/500000)⟩, ⟨areaIndex (2,3,7),true,(7821/50000)⟩, ⟨areaIndex (4,5,7),true,(74387/500000)⟩,
   ⟨areaIndex (2,3,4),false,(165679/250000)⟩, ⟨areaIndex (2,4,5),false,(692021/1000000)⟩, ⟨areaIndex (2,4,7),true,(306/3125)⟩,
   ⟨areaIndex (2,3,4),true,(307979/1000000)⟩, ⟨areaIndex (1,5,9),true,(162281/500000)⟩, ⟨areaIndex (1,3,4),true,(305721/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(38937/125000)⟩, ⟨areaIndex (2,3,8),true,(121979/1000000)⟩, ⟨areaIndex (1,3,8),true,(119721/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[142, 43, 36, 243, 27, 215, 203],⟨areaIndex (3,7,9),true,(127619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[187, 3, 220, 223, 228, 213, 22],⟨areaIndex (2,7,8),true,(118419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[188, 4, 221, 224, 228, 24, 22],⟨areaIndex (2,7,9),true,(73091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 209, 215, 13, 231, 17, 225],⟨areaIndex (1,7,8),true,(49429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[187, 202, 37, 216, 13, 35],⟨areaIndex (0,4,8),true,(11937/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[39, 5, 3, 215, 255, 253, 35],⟨areaIndex (0,1,7),true,(64413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[40, 6, 4, 216, 10, 218],⟨areaIndex (2,4,7),false,(107317/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[189, 204, 4, 217, 17, 211, 210],⟨areaIndex (3,7,8),true,(3847/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[189, 210, 212, 214, 247, 23, 243],⟨areaIndex (0,7,8),true,(48841/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[190, 211, 213, 215, 232, 34, 16],⟨areaIndex (1,8,9),true,(42997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[191, 212, 214, 216, 165, 14],⟨areaIndex (2,5,8),false,(75197/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[192, 213, 215, 217, 226, 33, 31],⟨areaIndex (2,8,9),true,(43319/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(43319/250000)⟩, ⟨areaIndex (2,5,8),false,(75197/125000)⟩, ⟨areaIndex (1,8,9),true,(42997/250000)⟩,
   ⟨areaIndex (0,7,8),true,(48841/500000)⟩, ⟨areaIndex (3,7,8),true,(3847/40000)⟩, ⟨areaIndex (2,4,7),false,(107317/250000)⟩,
   ⟨areaIndex (0,1,7),true,(64413/500000)⟩, ⟨areaIndex (0,4,8),true,(11937/100000)⟩, ⟨areaIndex (1,7,8),true,(49429/500000)⟩,
   ⟨areaIndex (2,7,9),true,(73091/500000)⟩, ⟨areaIndex (2,7,8),true,(118419/1000000)⟩, ⟨areaIndex (3,7,9),true,(127619/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[193, 214, 216, 218, 11, 30, 209],⟨areaIndex (7,8,9),true,(134741/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 213],⟨areaIndex (0,4,9),true,(174383/250000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 253, 28],⟨areaIndex (0,1,3),true,(35657/100000)⟩⟩, .regular ⟨.polynomial 28,[9, 6, 11],⟨areaIndex (0,1,8),true,(162683/500000)⟩⟩,
   .regular ⟨.polynomial 29,[259, 255, 17],⟨areaIndex (0,2,3),true,(17121/50000)⟩⟩, .regular ⟨.polynomial 32,[30, 12, 223],⟨areaIndex (0,3,4),true,(330059/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[257, 249, 17],⟨areaIndex (0,3,9),true,(313619/1000000)⟩⟩, .regular ⟨.polynomial 35,[241, 238, 21],⟨areaIndex (1,4,5),true,(167387/500000)⟩⟩,
   .regular ⟨.polynomial 36,[241, 10, 218],⟨areaIndex (1,4,9),true,(89497/250000)⟩⟩, .regular ⟨.polynomial 38,[26, 231, 23],⟨areaIndex (2,4,5),true,(169847/500000)⟩⟩,
   .regular ⟨.polynomial 39,[234, 10, 220],⟨areaIndex (2,4,9),true,(89819/250000)⟩⟩, .regular ⟨.polynomial 40,[233, 21, 23],⟨areaIndex (2,5,8),true,(66873/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(66873/200000)⟩, ⟨areaIndex (2,4,9),true,(89819/250000)⟩, ⟨areaIndex (2,4,5),true,(169847/500000)⟩,
   ⟨areaIndex (1,4,9),true,(89497/250000)⟩, ⟨areaIndex (1,4,5),true,(167387/500000)⟩, ⟨areaIndex (0,3,9),true,(313619/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(330059/1000000)⟩, ⟨areaIndex (0,2,3),true,(17121/50000)⟩, ⟨areaIndex (0,1,8),true,(162683/500000)⟩,
   ⟨areaIndex (0,1,3),true,(35657/100000)⟩, ⟨areaIndex (0,4,9),true,(174383/250000)⟩, ⟨areaIndex (7,8,9),true,(134741/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[234, 21, 221],⟨areaIndex (2,5,9),true,(166091/500000)⟩⟩, .regular ⟨.polynomial 42,[231, 17, 225],⟨areaIndex (3,4,7),true,(11287/40000)⟩⟩,
   .regular ⟨.polynomial 43,[226, 224, 13],⟨areaIndex (4,7,9),true,(320741/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 4, 13, 253, 212],⟨areaIndex (0,2,9),true,(121509/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 22, 14, 256, 0, 250, 221],⟨areaIndex (1,7,9),true,(17363/125000)⟩⟩, .regular ⟨.polynomial 47,[11, 239, 3, 273, 268, 7, 184],⟨areaIndex (0,4,7),true,(61393/500000)⟩⟩,
   .regular ⟨.polynomial 44,[38, 240, 4, 259, 252, 246, 34],⟨areaIndex (1,3,7),true,(134907/1000000)⟩⟩, .regular ⟨.polynomial 13,[268, 234, 264, 237, 17, 235, 211],⟨areaIndex (0,3,8),true,(117701/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[282, 5, 258, 2, 4, 254, 25],⟨areaIndex (0,1,9),true,(122413/1000000)⟩⟩, .regular ⟨.polynomial 51,[18, 231, 1, 12, 17, 238, 221],⟨areaIndex (1,3,8),true,(11993/100000)⟩⟩,
   .regular ⟨.polynomial 46,[250, 232, 238, 11, 10, 239, 214],⟨areaIndex (2,3,8),true,(122111/1000000)⟩⟩, .regular ⟨.polynomial 15,[278, 5, 40],⟨areaIndex (0,2,4),true,(156853/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(156853/500000)⟩, ⟨areaIndex (2,3,8),true,(122111/1000000)⟩, ⟨areaIndex (1,3,8),true,(11993/100000)⟩,
   ⟨areaIndex (0,1,9),true,(122413/1000000)⟩, ⟨areaIndex (0,3,8),true,(117701/1000000)⟩, ⟨areaIndex (1,3,7),true,(134907/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(61393/500000)⟩, ⟨areaIndex (1,7,9),true,(17363/125000)⟩, ⟨areaIndex (0,2,9),true,(121509/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(320741/1000000)⟩, ⟨areaIndex (3,4,7),true,(11287/40000)⟩, ⟨areaIndex (2,5,9),true,(166091/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 18,[2, 257, 242],⟨areaIndex (1,3,4),true,(30593/100000)⟩⟩, .regular ⟨.polynomial 20,[256, 8, 234],⟨areaIndex (1,5,9),true,(40613/125000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 250, 244],⟨areaIndex (2,3,4),true,(308111/1000000)⟩⟩, .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 42] ⟨areaIndex (2,4,7),true,(99377/1000000)⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(691889/1000000)⟩⟩, .regular ⟨.polynomial 25,[19],⟨areaIndex (2,3,4),false,(330153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[238, 11, 281, 36, 279, 22, 250],⟨areaIndex (4,5,7),true,(148911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[238, 265, 13, 37, 26, 273, 4],⟨areaIndex (2,3,7),true,(7831/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[238, 0, 283, 287, 176, 20, 248],⟨areaIndex (5,7,8),true,(61497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[187, 43, 36, 288, 26, 260, 248],⟨areaIndex (3,7,9),true,(12771/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[232, 3, 265, 268, 273, 258, 22],⟨areaIndex (2,7,8),true,(59231/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[233, 4, 266, 269, 273, 24, 22],⟨areaIndex (2,7,9),true,(73161/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(73161/500000)⟩, ⟨areaIndex (2,7,8),true,(59231/500000)⟩, ⟨areaIndex (3,7,9),true,(12771/100000)⟩,
   ⟨areaIndex (5,7,8),true,(61497/500000)⟩, ⟨areaIndex (2,3,7),true,(7831/50000)⟩, ⟨areaIndex (4,5,7),true,(148911/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(330153/500000)⟩, ⟨areaIndex (2,4,5),false,(691889/1000000)⟩, ⟨areaIndex (2,4,7),true,(99377/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(308111/1000000)⟩, ⟨areaIndex (1,5,9),true,(40613/125000)⟩, ⟨areaIndex (1,3,4),true,(30593/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 254, 260, 13, 276, 17, 270],⟨areaIndex (1,7,8),true,(49451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[232, 247, 37, 261, 13, 35],⟨areaIndex (0,4,8),true,(23929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[39, 5, 3, 260, 300, 298, 34],⟨areaIndex (0,1,7),true,(64461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[233, 248, 3, 261, 16, 255, 254],⟨areaIndex (3,7,8),true,(96189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[233, 254, 256, 258, 291, 22, 287],⟨areaIndex (0,7,8),true,(97743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[234, 255, 257, 259, 34, 39, 286],⟨areaIndex (0,8,9),true,(175579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[235, 256, 258, 260, 277, 33, 16],⟨areaIndex (1,8,9),true,(172123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[236, 257, 259, 261, 210, 14],⟨areaIndex (2,5,8),false,(120311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[237, 258, 260, 262, 271, 33, 31],⟨areaIndex (2,8,9),true,(173487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[238, 259, 261, 263, 11, 30, 254],⟨areaIndex (7,8,9),true,(134791/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 258],⟨areaIndex (0,4,9),true,(697593/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 298, 28],⟨areaIndex (0,1,3),true,(356829/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(356829/1000000)⟩, ⟨areaIndex (0,4,9),true,(697593/1000000)⟩, ⟨areaIndex (7,8,9),true,(134791/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(173487/1000000)⟩, ⟨areaIndex (2,5,8),false,(120311/200000)⟩, ⟨areaIndex (1,8,9),true,(172123/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(175579/500000)⟩, ⟨areaIndex (0,7,8),true,(97743/1000000)⟩, ⟨areaIndex (3,7,8),true,(96189/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(64461/500000)⟩, ⟨areaIndex (0,4,8),true,(23929/200000)⟩, ⟨areaIndex (1,7,8),true,(49451/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[9, 7, 11],⟨areaIndex (0,1,8),true,(325567/1000000)⟩⟩, .regular ⟨.polynomial 29,[304, 300, 17],⟨areaIndex (0,2,3),true,(17131/50000)⟩⟩,
   .regular ⟨.polynomial 30,[305, 32, 22],⟨areaIndex (0,2,4),true,(315163/1000000)⟩⟩, .regular ⟨.polynomial 32,[31, 13, 269],⟨areaIndex (0,3,4),true,(165173/500000)⟩⟩,
   .regular ⟨.polynomial 33,[303, 295, 18],⟨areaIndex (0,3,9),true,(31371/100000)⟩⟩, .regular ⟨.polynomial 35,[287, 284, 22],⟨areaIndex (1,4,5),true,(334911/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[287, 11, 264],⟨areaIndex (1,4,9),true,(358123/1000000)⟩⟩, .regular ⟨.polynomial 38,[27, 277, 24],⟨areaIndex (2,4,5),true,(42661/125000)⟩⟩,
   .regular ⟨.polynomial 39,[280, 11, 266],⟨areaIndex (2,4,9),true,(359487/1000000)⟩⟩, .regular ⟨.polynomial 40,[279, 22, 24],⟨areaIndex (2,5,8),true,(41807/125000)⟩⟩,
   .regular ⟨.polynomial 41,[280, 22, 267],⟨areaIndex (2,5,9),true,(166161/500000)⟩⟩, .regular ⟨.polynomial 42,[277, 19, 271],⟨areaIndex (3,4,7),true,(282189/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(282189/1000000)⟩, ⟨areaIndex (2,5,9),true,(166161/500000)⟩, ⟨areaIndex (2,5,8),true,(41807/125000)⟩,
   ⟨areaIndex (2,4,9),true,(359487/1000000)⟩, ⟨areaIndex (2,4,5),true,(42661/125000)⟩, ⟨areaIndex (1,4,9),true,(358123/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(334911/1000000)⟩, ⟨areaIndex (0,3,9),true,(31371/100000)⟩, ⟨areaIndex (0,3,4),true,(165173/500000)⟩,
   ⟨areaIndex (0,2,4),true,(315163/1000000)⟩, ⟨areaIndex (0,2,3),true,(17131/50000)⟩, ⟨areaIndex (0,1,8),true,(325567/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[272, 270, 14],⟨areaIndex (4,7,9),true,(320791/1000000)⟩⟩, .regular ⟨.polynomial 52,[323, 4, 10, 299, 264],⟨areaIndex (1,2,4),true,(93153/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 272, 15, 286, 257],⟨areaIndex (0,4,8),true,(4793/40000)⟩⟩, .regular ⟨.polynomial 7,[42, 6, 16, 301, 260],⟨areaIndex (0,2,9),true,(487/4000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 25, 17, 304, 0, 298, 269],⟨areaIndex (1,7,9),true,(69503/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 287, 5, 321, 316, 9, 232],⟨areaIndex (0,4,7),true,(123031/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 288, 6, 307, 300, 294, 37],⟨areaIndex (1,3,7),true,(134963/1000000)⟩⟩, .regular ⟨.polynomial 13,[316, 282, 312, 285, 20, 283, 259],⟨areaIndex (0,3,8),true,(29427/250000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 278, 0, 13, 19, 285, 268],⟨areaIndex (1,3,8),true,(3/25)⟩⟩, .regular ⟨.polynomial 46,[297, 279, 285, 12, 11, 286, 261],⟨areaIndex (2,3,8),true,(24429/200000)⟩⟩,
   .regular ⟨.polynomial 15,[325, 4, 42],⟨areaIndex (0,2,4),true,(19713/62500)⟩⟩, .regular ⟨.polynomial 18,[2, 304, 289],⟨areaIndex (1,3,4),true,(153/500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(153/500)⟩, ⟨areaIndex (0,2,4),true,(19713/62500)⟩, ⟨areaIndex (2,3,8),true,(24429/200000)⟩,
   ⟨areaIndex (1,3,8),true,(3/25)⟩, ⟨areaIndex (0,3,8),true,(29427/250000)⟩, ⟨areaIndex (1,3,7),true,(134963/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(123031/1000000)⟩, ⟨areaIndex (1,7,9),true,(69503/500000)⟩, ⟨areaIndex (0,2,9),true,(487/4000)⟩,
   ⟨areaIndex (0,4,8),true,(4793/40000)⟩, ⟨areaIndex (1,2,4),true,(93153/1000000)⟩, ⟨areaIndex (4,7,9),true,(320791/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[303, 7, 281],⟨areaIndex (1,5,9),true,(162503/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 297, 291],⟨areaIndex (2,3,4),true,(61629/200000)⟩⟩,
   .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [14, 44] ⟨areaIndex (2,4,7),true,(100047/1000000)⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(138371/200000)⟩⟩,
   .regular ⟨.polynomial 25,[20],⟨areaIndex (2,3,4),false,(82339/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[285, 10, 328, 38, 326, 23, 297],⟨areaIndex (4,5,7),true,(37237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[285, 312, 12, 39, 28, 320, 4],⟨areaIndex (2,3,7),true,(78337/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[285, 0, 330, 334, 223, 21, 295],⟨areaIndex (5,7,8),true,(24601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[234, 45, 39, 335, 27, 307, 295],⟨areaIndex (3,7,9),true,(127737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[281, 20, 324, 15, 343, 19, 319],⟨areaIndex (1,2,7),true,(11627/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[282, 292, 40, 19, 344, 20, 320],⟨areaIndex (1,2,8),true,(93061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[281, 5, 314, 317, 0, 307, 25],⟨areaIndex (2,7,8),true,(59241/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(59241/500000)⟩, ⟨areaIndex (1,2,8),true,(93061/1000000)⟩, ⟨areaIndex (1,2,7),true,(11627/125000)⟩,
   ⟨areaIndex (3,7,9),true,(127737/1000000)⟩, ⟨areaIndex (5,7,8),true,(24601/200000)⟩, ⟨areaIndex (2,3,7),true,(78337/500000)⟩,
   ⟨areaIndex (4,5,7),true,(37237/250000)⟩, ⟨areaIndex (2,3,4),false,(82339/125000)⟩, ⟨areaIndex (2,4,5),false,(138371/200000)⟩,
   ⟨areaIndex (2,4,7),true,(100047/1000000)⟩, ⟨areaIndex (2,3,4),true,(61629/200000)⟩, ⟨areaIndex (1,5,9),true,(162503/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[282, 6, 315, 318, 322, 27, 25],⟨areaIndex (2,7,9),true,(146359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 303, 309, 15, 3, 18, 319],⟨areaIndex (1,7,8),true,(49463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[281, 296, 41, 310, 15, 39],⟨areaIndex (0,4,8),true,(59927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[43, 7, 3, 309, 349, 347, 38],⟨areaIndex (0,1,7),true,(64477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[282, 297, 3, 310, 18, 304, 303],⟨areaIndex (3,7,8),true,(96193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[282, 303, 305, 307, 340, 23, 336],⟨areaIndex (0,7,8),true,(48891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[283, 304, 306, 308, 37, 43, 335],⟨areaIndex (0,8,9),true,(175591/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[284, 305, 307, 309, 326, 36, 18],⟨areaIndex (1,8,9),true,(172161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[285, 306, 308, 310, 259, 16],⟨areaIndex (2,5,8),false,(12031/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[286, 307, 309, 311, 320, 36, 34],⟨areaIndex (2,8,9),true,(173543/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 306],⟨areaIndex (0,4,9),true,(21801/31250)⟩⟩, .regular ⟨.polynomial 50,[7, 346, 28],⟨areaIndex (0,1,3),true,(356917/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(356917/1000000)⟩, ⟨areaIndex (0,4,9),true,(21801/31250)⟩, ⟨areaIndex (2,8,9),true,(173543/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(12031/20000)⟩, ⟨areaIndex (1,8,9),true,(172161/1000000)⟩, ⟨areaIndex (0,8,9),true,(175591/500000)⟩,
   ⟨areaIndex (0,7,8),true,(48891/500000)⟩, ⟨areaIndex (3,7,8),true,(96193/1000000)⟩, ⟨areaIndex (0,1,7),true,(64477/500000)⟩,
   ⟨areaIndex (0,4,8),true,(59927/500000)⟩, ⟨areaIndex (1,7,8),true,(49463/500000)⟩, ⟨areaIndex (2,7,9),true,(146359/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[8, 6, 10],⟨areaIndex (0,1,8),true,(162831/500000)⟩⟩, .regular ⟨.polynomial 29,[352, 348, 18],⟨areaIndex (0,2,3),true,(171337/500000)⟩⟩,
   .regular ⟨.polynomial 30,[353, 32, 23],⟨areaIndex (0,2,4),true,(158039/500000)⟩⟩, .regular ⟨.polynomial 32,[31, 12, 317],⟨areaIndex (0,3,4),true,(165281/500000)⟩⟩,
   .regular ⟨.polynomial 33,[351, 343, 19],⟨areaIndex (0,3,9),true,(313737/1000000)⟩⟩, .regular ⟨.polynomial 35,[335, 332, 23],⟨areaIndex (1,4,5),true,(83737/250000)⟩⟩,
   .regular ⟨.polynomial 36,[335, 10, 312],⟨areaIndex (1,4,9),true,(358161/1000000)⟩⟩, .regular ⟨.polynomial 38,[28, 325, 25],⟨areaIndex (2,4,5),true,(68399/200000)⟩⟩,
   .regular ⟨.polynomial 39,[328, 10, 314],⟨areaIndex (2,4,9),true,(359543/1000000)⟩⟩, .regular ⟨.polynomial 40,[327, 21, 25],⟨areaIndex (2,5,8),true,(334487/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[328, 21, 315],⟨areaIndex (2,5,9),true,(332359/1000000)⟩⟩, .regular ⟨.polynomial 42,[325, 18, 319],⟨areaIndex (3,4,7),true,(282193/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(282193/1000000)⟩, ⟨areaIndex (2,5,9),true,(332359/1000000)⟩, ⟨areaIndex (2,5,8),true,(334487/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(359543/1000000)⟩, ⟨areaIndex (2,4,5),true,(68399/200000)⟩, ⟨areaIndex (1,4,9),true,(358161/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(83737/250000)⟩, ⟨areaIndex (0,3,9),true,(313737/1000000)⟩, ⟨areaIndex (0,3,4),true,(165281/500000)⟩,
   ⟨areaIndex (0,2,4),true,(158039/500000)⟩, ⟨areaIndex (0,2,3),true,(171337/500000)⟩, ⟨areaIndex (0,1,8),true,(162831/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 52,[370, 3, 9, 346, 311],⟨areaIndex (1,2,4),true,(93287/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 319, 14, 333, 304],⟨areaIndex (0,4,8),true,(59969/500000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 332, 2, 366, 361, 6, 277],⟨areaIndex (0,4,7),true,(2463/20000)⟩⟩, .regular ⟨.polynomial 44,[39, 333, 3, 352, 345, 339, 35],⟨areaIndex (1,3,7),true,(6749/50000)⟩⟩,
   .regular ⟨.polynomial 13,[361, 327, 357, 330, 17, 328, 304],⟨areaIndex (0,3,8),true,(7357/62500)⟩⟩, .regular ⟨.polynomial 51,[17, 323, 0, 10, 16, 330, 313],⟨areaIndex (1,3,8),true,(60013/500000)⟩⟩,
   .regular ⟨.polynomial 46,[342, 324, 330, 9, 8, 331, 306],⟨areaIndex (2,3,8),true,(61077/500000)⟩⟩, .regular ⟨.polynomial 15,[370, 4, 40],⟨areaIndex (0,2,4),true,(316197/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 349, 334],⟨areaIndex (1,3,4),true,(153013/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 341, 335],⟨areaIndex (2,3,4),true,(154077/500000)⟩⟩,
   .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [10, 41] ⟨areaIndex (2,4,7),true,(12561/125000)⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(345923/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(345923/500000)⟩, ⟨areaIndex (2,4,7),true,(12561/125000)⟩, ⟨areaIndex (2,3,4),true,(154077/500000)⟩,
   ⟨areaIndex (1,3,4),true,(153013/500000)⟩, ⟨areaIndex (0,2,4),true,(316197/1000000)⟩, ⟨areaIndex (2,3,8),true,(61077/500000)⟩,
   ⟨areaIndex (1,3,8),true,(60013/500000)⟩, ⟨areaIndex (0,3,8),true,(7357/62500)⟩, ⟨areaIndex (1,3,7),true,(6749/50000)⟩,
   ⟨areaIndex (0,4,7),true,(2463/20000)⟩, ⟨areaIndex (0,4,8),true,(59969/500000)⟩, ⟨areaIndex (1,2,4),true,(93287/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[328, 8, 371, 32, 369, 18, 340],⟨areaIndex (4,5,7),true,(148959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[328, 355, 10, 33, 23, 363, 3],⟨areaIndex (2,3,7),true,(15669/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[328, 0, 373, 377, 266, 16, 338],⟨areaIndex (5,7,8),true,(123009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[277, 39, 33, 378, 22, 350, 338],⟨areaIndex (3,7,9),true,(31937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[324, 334, 33, 14, 386, 15, 362],⟨areaIndex (1,2,8),true,(46557/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[323, 4, 356, 359, 0, 349, 19],⟨areaIndex (2,7,8),true,(59247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[324, 5, 357, 360, 364, 21, 19],⟨areaIndex (2,7,9),true,(146369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[322, 337, 33, 351, 11, 32],⟨areaIndex (0,4,8),true,(7497/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[35, 5, 2, 350, 390, 388, 31],⟨areaIndex (0,1,7),true,(128969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[323, 338, 2, 351, 14, 345, 344],⟨areaIndex (3,7,8),true,(48097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[323, 344, 346, 348, 381, 19, 377],⟨areaIndex (0,7,8),true,(489/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[324, 345, 347, 349, 30, 36, 376],⟨areaIndex (0,8,9),true,(351193/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(351193/1000000)⟩, ⟨areaIndex (0,7,8),true,(489/5000)⟩, ⟨areaIndex (3,7,8),true,(48097/500000)⟩,
   ⟨areaIndex (0,1,7),true,(128969/1000000)⟩, ⟨areaIndex (0,4,8),true,(7497/62500)⟩, ⟨areaIndex (2,7,9),true,(146369/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(59247/500000)⟩, ⟨areaIndex (1,2,8),true,(46557/500000)⟩, ⟨areaIndex (3,7,9),true,(31937/250000)⟩,
   ⟨areaIndex (5,7,8),true,(123009/1000000)⟩, ⟨areaIndex (2,3,7),true,(15669/100000)⟩, ⟨areaIndex (4,5,7),true,(148959/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[325, 346, 348, 350, 359, 27, 25],⟨areaIndex (2,8,9),true,(86779/500000)⟩⟩, .regular ⟨.polynomial 26,[2, 345],⟨areaIndex (0,4,9),true,(13953/20000)⟩⟩,
   .regular ⟨.polynomial 30,[389, 23, 15],⟨areaIndex (0,2,4),true,(158319/500000)⟩⟩, .regular ⟨.polynomial 32,[22, 7, 353],⟨areaIndex (0,3,4),true,(41333/125000)⟩⟩,
   .regular ⟨.polynomial 33,[387, 379, 12],⟨areaIndex (0,3,9),true,(78437/250000)⟩⟩, .regular ⟨.polynomial 35,[371, 368, 16],⟨areaIndex (1,4,5),true,(334959/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 360, 17],⟨areaIndex (2,4,5),true,(342447/1000000)⟩⟩, .regular ⟨.polynomial 39,[363, 6, 349],⟨areaIndex (2,4,9),true,(179779/500000)⟩⟩,
   .regular ⟨.polynomial 40,[362, 14, 17],⟨areaIndex (2,5,8),true,(334503/1000000)⟩⟩, .regular ⟨.polynomial 42,[359, 11, 353],⟨areaIndex (3,4,7),true,(141097/500000)⟩⟩,
   .regular ⟨.polynomial 52,[404, 2, 7, 380, 345],⟨areaIndex (1,2,4),true,(93367/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 353, 9, 367, 338],⟨areaIndex (0,4,8),true,(60003/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(60003/500000)⟩, ⟨areaIndex (1,2,4),true,(93367/1000000)⟩, ⟨areaIndex (3,4,7),true,(141097/500000)⟩,
   ⟨areaIndex (2,5,8),true,(334503/1000000)⟩, ⟨areaIndex (2,4,9),true,(179779/500000)⟩, ⟨areaIndex (2,4,5),true,(342447/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(334959/1000000)⟩, ⟨areaIndex (0,3,9),true,(78437/250000)⟩, ⟨areaIndex (0,3,4),true,(41333/125000)⟩,
   ⟨areaIndex (0,2,4),true,(158319/500000)⟩, ⟨areaIndex (0,4,9),true,(13953/20000)⟩, ⟨areaIndex (2,8,9),true,(86779/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 47,[8, 366, 2, 400, 395, 5, 311],⟨areaIndex (0,4,7),true,(61611/500000)⟩⟩, .regular ⟨.polynomial 44,[28, 367, 3, 386, 379, 373, 25],⟨areaIndex (1,3,7),true,(26997/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[354, 0, 397, 17, 395, 8, 366],⟨areaIndex (4,5,7),true,(37241/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[301, 21, 16, 402, 10, 374, 362],⟨areaIndex (3,7,9),true,(127753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[348, 358, 16, 4, 410, 5, 386],⟨areaIndex (1,2,8),true,(46573/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[347, 2, 380, 383, 0, 373, 8],⟨areaIndex (2,7,8),true,(118501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[343, 364, 366, 368, 401, 5, 397],⟨areaIndex (0,7,8),true,(24453/250000)⟩⟩, .regular ⟨.polynomial 33,[402, 394, 3],⟨areaIndex (0,3,9),true,(313753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[306, 2, 1, 407, 0, 379, 367],⟨areaIndex (3,7,9),true,(31939/250000)⟩⟩, .regular ⟨.polynomial 33,[404, 396, 0],⟨areaIndex (0,3,9),true,(78439/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(78439/250000)⟩, ⟨areaIndex (3,7,9),true,(31939/250000)⟩, ⟨areaIndex (0,3,9),true,(313753/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(24453/250000)⟩, ⟨areaIndex (2,7,8),true,(118501/1000000)⟩, ⟨areaIndex (1,2,8),true,(46573/500000)⟩,
   ⟨areaIndex (3,7,9),true,(127753/1000000)⟩, ⟨areaIndex (4,5,7),true,(37241/250000)⟩, ⟨areaIndex (1,3,7),true,(26997/200000)⟩,
   ⟨areaIndex (0,4,7),true,(61611/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(78439/250000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpppStage1
