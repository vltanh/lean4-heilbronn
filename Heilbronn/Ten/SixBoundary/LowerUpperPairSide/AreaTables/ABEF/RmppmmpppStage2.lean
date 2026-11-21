module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmppp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpppStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(356441/500000)), ((119863/1000000),(740521/1000000)), ((223461/1000000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(5234489787859/6280000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (5234489787859/6280000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 1 7 2 3 4 5

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 3 5 1 4 8 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 3 5 2 4 8 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (1,3,4,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (1,4,8,9)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,3,4,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,4,8,9)

def clause9 : Clause := [(relation9.index facts true).getD []]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (0,1,8) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (0,2,3) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (0,2,9) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (1,3,4) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (1,4,9) 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .fan (1,5,8) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (2,3,4) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,5) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,9) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (2,5,8) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (2,5,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (3,4,7) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (4,7,9) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 7 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 3 5 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 5 1 3 4 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 5 1 4 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 9 1 3 5 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 9 2 3 5 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((-1),[(0,4,5),(0,5,7)]), ((-1156/625),[(0,4,5)]), ((1156/625),[(4,5,7)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 7)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 7) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation34 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .fan (0,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 24, 22],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 1,[44, 23, 43, 25, 2],⟨areaIndex (1,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 24, 36, 26, 3],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 3,[38, 40, 28, 49, 37, 43, 5],⟨areaIndex (1,3,7),true,(51373/500000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 25, 18, 46, 42, 26, 5],⟨areaIndex (1,8,9),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 26, 19, 39, 34, 27, 6],⟨areaIndex (2,8,9),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 45, 30],⟨areaIndex (1,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 7,[46, 2, 21],⟨areaIndex (1,4,9),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 38, 32],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 9,[39, 3, 23],⟨areaIndex (2,4,9),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,4,9),true,(311473/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (1,4,9),true,(311473/1000000)⟩, ⟨areaIndex (1,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (2,8,9),true,(125473/1000000)⟩, ⟨areaIndex (1,8,9),true,(125473/1000000)⟩, ⟨areaIndex (1,3,7),true,(51373/500000)⟩,
   ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (1,3,8),true,(13833/125000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[44],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[24, 53, 69, 79, 75, 58, 43],⟨areaIndex (2,7,8),true,(113701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[25, 54, 70, 80, 75, 58, 4],⟨areaIndex (2,7,9),true,(138017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[22, 0, 65, 78, 73, 12, 34],⟨areaIndex (3,7,8),true,(95367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[23, 1, 66, 79, 73, 48, 33],⟨areaIndex (4,5,7),true,(2857/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[24, 2, 67, 80, 70, 44, 29],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[22, 32, 67, 73, 29, 27],⟨areaIndex (0,1,8),false,(747073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[22, 2, 56, 59, 67, 10, 53],⟨areaIndex (2,3,7),true,(29711/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 44, 50, 17, 66, 16, 60],⟨areaIndex (1,7,8),true,(94257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[8, 45, 51, 18, 10, 9],⟨areaIndex (2,5,8),false,(625289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 4, 8, 50, 90, 89, 87],⟨areaIndex (0,1,7),true,(15083/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, false⟩,[24, 41, 45, 47, 29, 28],⟨areaIndex (0,5,8),false,(72339/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(72339/100000)⟩, ⟨areaIndex (0,1,7),true,(15083/125000)⟩, ⟨areaIndex (2,5,8),false,(625289/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(94257/1000000)⟩, ⟨areaIndex (2,3,7),true,(29711/200000)⟩, ⟨areaIndex (0,1,8),false,(747073/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(4717/40000)⟩, ⟨areaIndex (4,5,7),true,(2857/20000)⟩, ⟨areaIndex (3,7,8),true,(95367/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(138017/1000000)⟩, ⟨areaIndex (2,7,8),true,(113701/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[25, 42, 46, 48, 17, 66],⟨areaIndex (1,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[26, 43, 47, 49, 66, 17, 61],⟨areaIndex (1,8,9),true,(157407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[27, 44, 48, 50, 17, 60],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[28, 45, 49, 51, 16, 15],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[29, 46, 50, 52, 61, 18, 54],⟨areaIndex (2,8,9),true,(157407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[30, 47, 51, 53, 49, 44, 42],⟨areaIndex (7,8,9),true,(61309/500000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 81, 9],⟨areaIndex (0,1,8),true,(307921/1000000)⟩⟩, .regular ⟨.polynomial 13,[94, 90, 11],⟨areaIndex (0,2,3),true,(66911/200000)⟩⟩,
   .regular ⟨.polynomial 14,[95, 82, 17],⟨areaIndex (0,2,9),true,(324017/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 72, 57],⟨areaIndex (1,3,4),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 8, 48],⟨areaIndex (1,4,9),true,(343407/1000000)⟩⟩, .regular ⟨.polynomial 17,[72, 14, 17],⟨areaIndex (1,5,8),true,(152591/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(152591/500000)⟩, ⟨areaIndex (1,4,9),true,(343407/1000000)⟩, ⟨areaIndex (1,3,4),true,(74869/250000)⟩,
   ⟨areaIndex (0,2,9),true,(324017/1000000)⟩, ⟨areaIndex (0,2,3),true,(66911/200000)⟩, ⟨areaIndex (0,1,8),true,(307921/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(61309/500000)⟩, ⟨areaIndex (2,8,9),true,(157407/1000000)⟩, ⟨areaIndex (2,5,8),false,(301689/500000)⟩,
   ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (1,8,9),true,(157407/1000000)⟩, ⟨areaIndex (1,3,8),true,(28369/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 18,[9, 66, 60],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 19,[68, 65, 20],⟨areaIndex (2,4,5),true,(6577/20000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 9, 52],⟨areaIndex (2,4,9),true,(343407/1000000)⟩⟩, .regular ⟨.polynomial 21,[67, 25, 21],⟨areaIndex (2,5,8),true,(162313/500000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 25, 53],⟨areaIndex (2,5,9),true,(324017/1000000)⟩⟩, .regular ⟨.polynomial 23,[65, 25, 57],⟨areaIndex (3,4,7),true,(281367/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[58, 56, 12],⟨areaIndex (4,7,9),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 25,[6, 97, 68, 106, 5, 102, 32],⟨areaIndex (0,4,7),true,(117033/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[66, 5, 63, 6, 65, 74, 31],⟨areaIndex (5,8,9),true,(24677/250000)⟩⟩, .regular ⟨.polynomial 27,[11, 73, 3, 92, 85, 79, 33],⟨areaIndex (1,3,7),true,(32951/250000)⟩⟩,
   .regular ⟨.polynomial 28,[86, 5, 3, 93, 11, 74, 34],⟨areaIndex (1,7,9),true,(129059/1000000)⟩⟩, .regular ⟨.polynomial 29,[89, 61, 69, 12, 11, 70, 47],⟨areaIndex (1,3,8),true,(117153/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(117153/1000000)⟩, ⟨areaIndex (1,7,9),true,(129059/1000000)⟩, ⟨areaIndex (1,3,7),true,(32951/250000)⟩,
   ⟨areaIndex (5,8,9),true,(24677/250000)⟩, ⟨areaIndex (0,4,7),true,(117033/1000000)⟩, ⟨areaIndex (4,7,9),true,(154309/500000)⟩,
   ⟨areaIndex (3,4,7),true,(281367/1000000)⟩, ⟨areaIndex (2,5,9),true,(324017/1000000)⟩, ⟨areaIndex (2,5,8),true,(162313/500000)⟩,
   ⟨areaIndex (2,4,9),true,(343407/1000000)⟩, ⟨areaIndex (2,4,5),true,(6577/20000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[82, 62, 70, 9, 8, 71, 48],⟨areaIndex (2,3,8),true,(119293/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 88, 73],⟨areaIndex (1,3,4),true,(303153/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[87, 3, 63],⟨areaIndex (1,5,9),true,(315059/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 81, 75],⟨areaIndex (2,3,4),true,(305293/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[70, 66, 7],⟨areaIndex (4,5,9),true,(71177/250000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (2,4,5),false,(694707/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16],⟨areaIndex (2,3,4),false,(13423/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[66, 95, 11, 32, 23, 103, 3],⟨areaIndex (2,3,7),true,(150541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[67, 96, 12, 33, 23, 100, 17],⟨areaIndex (2,7,9),true,(19359/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[38, 36, 108, 34, 67, 33],⟨areaIndex (0,5,7),false,(606697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[65, 1, 108, 121, 116, 9, 77],⟨areaIndex (3,7,8),true,(96523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[66, 2, 109, 122, 116, 21, 6],⟨areaIndex (4,5,7),true,(30059/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(30059/200000)⟩, ⟨areaIndex (3,7,8),true,(96523/1000000)⟩, ⟨areaIndex (0,5,7),false,(606697/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19359/125000)⟩, ⟨areaIndex (2,3,7),true,(150541/1000000)⟩, ⟨areaIndex (2,3,4),false,(13423/20000)⟩,
   ⟨areaIndex (2,4,5),false,(694707/1000000)⟩, ⟨areaIndex (4,5,9),true,(71177/250000)⟩, ⟨areaIndex (2,3,4),true,(305293/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(315059/1000000)⟩, ⟨areaIndex (1,3,4),true,(303153/1000000)⟩, ⟨areaIndex (2,3,8),true,(119293/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[67, 3, 110, 123, 113, 20, 15],⟨areaIndex (5,7,8),true,(31201/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[64, 1, 98, 101, 106, 91, 21],⟨areaIndex (2,7,8),true,(58717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 86, 92, 13, 108, 16, 102],⟨areaIndex (1,7,8),true,(12297/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 87, 93, 14, 8],⟨areaIndex (2,3,8),false,(9703/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 4, 92, 95, 10],⟨areaIndex (4,5,7),false,(508707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[37, 4, 3, 93, 133, 132, 34],⟨areaIndex (0,1,7),true,(63063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[67, 84, 88, 90, 125, 22, 120],⟨areaIndex (0,7,8),true,(48413/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[68, 85, 89, 91, 108, 32, 16],⟨areaIndex (1,8,9),true,(84117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[69, 86, 90, 92, 57, 14],⟨areaIndex (2,5,8),false,(150501/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[70, 87, 91, 93, 102, 30, 28],⟨areaIndex (2,8,9),true,(8483/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[71, 88, 92, 94, 90, 27, 83],⟨areaIndex (7,8,9),true,(63667/500000)⟩⟩, .support 33 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (1156/625)⟩ [6, 13] ⟨areaIndex (0,4,5),false,(378511/500000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(378511/500000)⟩, ⟨areaIndex (7,8,9),true,(63667/500000)⟩, ⟨areaIndex (2,8,9),true,(8483/50000)⟩,
   ⟨areaIndex (2,5,8),false,(150501/250000)⟩, ⟨areaIndex (1,8,9),true,(84117/500000)⟩, ⟨areaIndex (0,7,8),true,(48413/500000)⟩,
   ⟨areaIndex (0,1,7),true,(63063/500000)⟩, ⟨areaIndex (4,5,7),false,(508707/1000000)⟩, ⟨areaIndex (2,3,8),false,(9703/20000)⟩,
   ⟨areaIndex (1,7,8),true,(12297/125000)⟩, ⟨areaIndex (2,7,8),true,(58717/500000)⟩, ⟨areaIndex (5,7,8),true,(31201/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[6, 5, 9],⟨areaIndex (0,1,8),true,(20083/62500)⟩⟩, .regular ⟨.polynomial 13,[136, 132, 17],⟨areaIndex (0,2,3),true,(336541/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[137, 124, 17],⟨areaIndex (0,2,9),true,(42609/125000)⟩⟩, .regular ⟨.polynomial 16,[114, 7, 89],⟨areaIndex (1,4,9),true,(177117/500000)⟩⟩,
   .regular ⟨.polynomial 17,[113, 13, 15],⟨areaIndex (1,5,8),true,(15809/50000)⟩⟩, .regular ⟨.polynomial 19,[108, 105, 17],⟨areaIndex (2,4,5),true,(67259/200000)⟩⟩,
   .regular ⟨.polynomial 20,[108, 8, 92],⟨areaIndex (2,4,9),true,(17783/50000)⟩⟩, .regular ⟨.polynomial 21,[107, 17, 18],⟨areaIndex (2,5,8),true,(167619/500000)⟩⟩,
   .regular ⟨.polynomial 22,[108, 23, 93],⟨areaIndex (2,5,9),true,(42609/125000)⟩⟩, .regular ⟨.polynomial 23,[105, 22, 97],⟨areaIndex (3,4,7),true,(282523/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[98, 96, 11],⟨areaIndex (4,7,9),true,(156667/500000)⟩⟩, .regular ⟨.polynomial 34,[117, 102, 116, 105, 19],⟨areaIndex (3,5,9),true,(19513/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(19513/200000)⟩, ⟨areaIndex (4,7,9),true,(156667/500000)⟩, ⟨areaIndex (3,4,7),true,(282523/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(42609/125000)⟩, ⟨areaIndex (2,5,8),true,(167619/500000)⟩, ⟨areaIndex (2,4,9),true,(17783/50000)⟩,
   ⟨areaIndex (2,4,5),true,(67259/200000)⟩, ⟨areaIndex (1,5,8),true,(15809/50000)⟩, ⟨areaIndex (1,4,9),true,(177117/500000)⟩,
   ⟨areaIndex (0,2,9),true,(42609/125000)⟩, ⟨areaIndex (0,2,3),true,(336541/1000000)⟩, ⟨areaIndex (0,1,8),true,(20083/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[148, 109, 141, 118, 30],⟨areaIndex (0,3,5),true,(46517/500000)⟩⟩, .regular ⟨.polynomial 25,[33, 139, 110, 148, 7, 144, 74],⟨areaIndex (0,4,7),true,(14843/125000)⟩⟩,
   .regular ⟨.polynomial 26,[108, 7, 105, 8, 2, 116, 31],⟨areaIndex (5,8,9),true,(54701/500000)⟩⟩, .regular ⟨.polynomial 27,[37, 115, 5, 134, 127, 121, 33],⟨areaIndex (1,3,7),true,(134089/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[128, 7, 5, 135, 12, 116, 34],⟨areaIndex (1,7,9),true,(134999/1000000)⟩⟩, .regular ⟨.polynomial 29,[131, 103, 111, 13, 12, 112, 89],⟨areaIndex (1,3,8),true,(23911/200000)⟩⟩,
   .regular ⟨.polynomial 30,[124, 104, 112, 11, 10, 113, 90],⟨areaIndex (2,3,8),true,(12181/100000)⟩⟩, .regular ⟨.polynomial 6,[1, 130, 115],⟨areaIndex (1,3,4),true,(61111/200000)⟩⟩,
   .regular ⟨.polynomial 31,[129, 3, 105],⟨areaIndex (1,5,9),true,(320999/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 123, 117],⟨areaIndex (2,3,4),true,(30781/100000)⟩⟩,
   .regular ⟨.polynomial 32,[112, 108, 7],⟨areaIndex (4,5,9),true,(147701/500000)⟩⟩, .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 40] ⟨areaIndex (2,4,7),true,(9717/100000)⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(9717/100000)⟩, ⟨areaIndex (4,5,9),true,(147701/500000)⟩, ⟨areaIndex (2,3,4),true,(30781/100000)⟩,
   ⟨areaIndex (1,5,9),true,(320999/1000000)⟩, ⟨areaIndex (1,3,4),true,(61111/200000)⟩, ⟨areaIndex (2,3,8),true,(12181/100000)⟩,
   ⟨areaIndex (1,3,8),true,(23911/200000)⟩, ⟨areaIndex (1,7,9),true,(134999/1000000)⟩, ⟨areaIndex (1,3,7),true,(134089/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(54701/500000)⟩, ⟨areaIndex (0,4,7),true,(14843/125000)⟩, ⟨areaIndex (0,3,5),true,(46517/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(69219/100000)⟩⟩, .regular ⟨.polynomial 11,[19],⟨areaIndex (2,3,4),false,(132741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[109, 138, 12, 32, 24, 146, 4],⟨areaIndex (2,3,7),true,(15253/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[110, 139, 13, 33, 24, 143, 20],⟨areaIndex (2,7,9),true,(80117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[107, 0, 150, 163, 15, 134, 16],⟨areaIndex (3,5,7),true,(27383/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[108, 1, 151, 164, 159, 10, 120],⟨areaIndex (3,7,8),true,(4843/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[109, 2, 152, 165, 159, 24, 7],⟨areaIndex (4,5,7),true,(6109/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[110, 3, 153, 166, 156, 23, 16],⟨areaIndex (5,7,8),true,(127659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[107, 1, 141, 144, 149, 134, 24],⟨areaIndex (2,7,8),true,(59277/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 129, 135, 14, 151, 17, 145],⟨areaIndex (1,7,8),true,(98757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 130, 136, 15, 8],⟨areaIndex (2,3,8),false,(95541/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[96, 6, 135, 8, 9, 108],⟨areaIndex (3,4,7),false,(561241/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(561241/1000000)⟩, ⟨areaIndex (2,3,8),false,(95541/200000)⟩, ⟨areaIndex (1,7,8),true,(98757/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(59277/500000)⟩, ⟨areaIndex (5,7,8),true,(127659/1000000)⟩, ⟨areaIndex (4,5,7),true,(6109/40000)⟩,
   ⟨areaIndex (3,7,8),true,(4843/50000)⟩, ⟨areaIndex (3,5,7),true,(27383/200000)⟩, ⟨areaIndex (2,7,9),true,(80117/500000)⟩,
   ⟨areaIndex (2,3,7),true,(15253/100000)⟩, ⟨areaIndex (2,3,4),false,(132741/200000)⟩, ⟨areaIndex (2,4,5),false,(69219/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[39, 4, 3, 136, 176, 175, 35],⟨areaIndex (0,1,7),true,(128273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[40, 5, 4, 137, 142, 25, 128],⟨areaIndex (3,7,9),true,(46949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, false⟩,[111, 128, 132, 134, 116, 38],⟨areaIndex (0,5,8),false,(720383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[112, 129, 133, 135, 170, 25, 165],⟨areaIndex (0,7,8),true,(97099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[113, 130, 134, 136, 153, 36, 19],⟨areaIndex (1,8,9),true,(21363/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[114, 131, 135, 137, 102, 16],⟨areaIndex (2,5,8),false,(601603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[115, 132, 136, 138, 147, 35, 33],⟨areaIndex (2,8,9),true,(34859/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[116, 133, 137, 139, 5, 32, 128],⟨areaIndex (7,8,9),true,(32057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[8, 132, 14, 140, 31, 173, 170],⟨areaIndex (0,5,8),true,(18601/200000)⟩⟩, .regular ⟨.polynomial 12,[8, 5, 11],⟨areaIndex (0,1,8),true,(324129/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[181, 177, 19],⟨areaIndex (0,2,3),true,(33853/100000)⟩⟩, .regular ⟨.polynomial 14,[182, 169, 19],⟨areaIndex (0,2,9),true,(173117/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(173117/500000)⟩, ⟨areaIndex (0,2,3),true,(33853/100000)⟩, ⟨areaIndex (0,1,8),true,(324129/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(18601/200000)⟩, ⟨areaIndex (7,8,9),true,(32057/250000)⟩, ⟨areaIndex (2,8,9),true,(34859/200000)⟩,
   ⟨areaIndex (2,5,8),false,(601603/1000000)⟩, ⟨areaIndex (1,8,9),true,(21363/125000)⟩, ⟨areaIndex (0,7,8),true,(97099/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(720383/1000000)⟩, ⟨areaIndex (3,7,9),true,(46949/500000)⟩, ⟨areaIndex (0,1,7),true,(128273/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[159, 7, 134],⟨areaIndex (1,4,9),true,(44613/125000)⟩⟩, .regular ⟨.polynomial 17,[158, 15, 17],⟨areaIndex (1,5,8),true,(39927/125000)⟩⟩,
   .regular ⟨.polynomial 19,[26, 150, 19],⟨areaIndex (2,4,5),true,(68579/200000)⟩⟩, .regular ⟨.polynomial 20,[153, 8, 137],⟨areaIndex (2,4,9),true,(72059/200000)⟩⟩,
   .regular ⟨.polynomial 21,[152, 19, 20],⟨areaIndex (2,5,8),true,(339213/1000000)⟩⟩, .regular ⟨.polynomial 22,[153, 25, 138],⟨areaIndex (2,5,9),true,(173117/500000)⟩⟩,
   .regular ⟨.polynomial 23,[150, 24, 142],⟨areaIndex (3,4,7),true,(14143/50000)⟩⟩, .regular ⟨.polynomial 24,[143, 141, 11],⟨areaIndex (4,7,9),true,(78557/250000)⟩⟩,
   .regular ⟨.polynomial 34,[162, 147, 161, 150, 21],⟨areaIndex (3,5,9),true,(19817/200000)⟩⟩, .regular ⟨.polynomial 35,[193, 154, 186, 163, 32],⟨areaIndex (0,3,5),true,(23343/250000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 184, 155, 193, 7, 189, 119],⟨areaIndex (0,4,7),true,(1499/12500)⟩⟩, .regular ⟨.polynomial 26,[153, 7, 150, 8, 2, 161, 33],⟨areaIndex (5,8,9),true,(3513/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(3513/31250)⟩, ⟨areaIndex (0,4,7),true,(1499/12500)⟩, ⟨areaIndex (0,3,5),true,(23343/250000)⟩,
   ⟨areaIndex (3,5,9),true,(19817/200000)⟩, ⟨areaIndex (4,7,9),true,(78557/250000)⟩, ⟨areaIndex (3,4,7),true,(14143/50000)⟩,
   ⟨areaIndex (2,5,9),true,(173117/500000)⟩, ⟨areaIndex (2,5,8),true,(339213/1000000)⟩, ⟨areaIndex (2,4,9),true,(72059/200000)⟩,
   ⟨areaIndex (2,4,5),true,(68579/200000)⟩, ⟨areaIndex (1,5,8),true,(39927/125000)⟩, ⟨areaIndex (1,4,9),true,(44613/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[40, 160, 5, 179, 172, 166, 35],⟨areaIndex (1,3,7),true,(4217/31250)⟩⟩, .regular ⟨.polynomial 28,[173, 7, 5, 180, 12, 161, 36],⟨areaIndex (1,7,9),true,(136689/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[176, 148, 156, 13, 12, 157, 134],⟨areaIndex (1,3,8),true,(24041/200000)⟩⟩, .regular ⟨.polynomial 30,[169, 149, 157, 11, 10, 158, 135],⟨areaIndex (2,3,8),true,(122757/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 175, 160],⟨areaIndex (1,3,4),true,(61241/200000)⟩⟩, .regular ⟨.polynomial 31,[174, 3, 150],⟨areaIndex (1,5,9),true,(322689/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 168, 162],⟨areaIndex (2,3,4),true,(308757/1000000)⟩⟩, .regular ⟨.polynomial 32,[157, 153, 7],⟨areaIndex (4,5,9),true,(18651/62500)⟩⟩,
   .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 42] ⟨areaIndex (2,4,7),true,(19869/200000)⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(691243/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19],⟨areaIndex (2,3,4),false,(131421/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[154, 183, 12, 34, 24, 191, 4],⟨areaIndex (2,3,7),true,(19181/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(19181/125000)⟩, ⟨areaIndex (2,3,4),false,(131421/200000)⟩, ⟨areaIndex (2,4,5),false,(691243/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(19869/200000)⟩, ⟨areaIndex (4,5,9),true,(18651/62500)⟩, ⟨areaIndex (2,3,4),true,(308757/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(322689/1000000)⟩, ⟨areaIndex (1,3,4),true,(61241/200000)⟩, ⟨areaIndex (2,3,8),true,(122757/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(24041/200000)⟩, ⟨areaIndex (1,7,9),true,(136689/1000000)⟩, ⟨areaIndex (1,3,7),true,(4217/31250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[155, 184, 13, 35, 24, 188, 20],⟨areaIndex (2,7,9),true,(81109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[126, 39, 33, 36, 155, 34],⟨areaIndex (0,5,7),false,(599001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[153, 1, 196, 209, 16, 180, 17],⟨areaIndex (3,5,7),true,(68683/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[154, 2, 197, 210, 205, 11, 166],⟨areaIndex (3,7,8),true,(96987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[155, 3, 198, 211, 205, 25, 8],⟨areaIndex (4,5,7),true,(77007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[156, 4, 199, 212, 32, 24, 17],⟨areaIndex (5,7,8),true,(128599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[153, 1, 187, 190, 195, 180, 25],⟨areaIndex (2,7,8),true,(118973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 175, 181, 15, 197, 18, 191],⟨areaIndex (1,7,8),true,(12367/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 176, 182, 16, 9],⟨areaIndex (2,3,8),false,(94221/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[142, 6, 181, 9, 10, 154],⟨areaIndex (3,4,7),false,(139199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 5, 182, 13, 12],⟨areaIndex (4,5,7),false,(249449/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[41, 5, 4, 183, 223, 222, 37],⟨areaIndex (0,1,7),true,(128729/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128729/1000000)⟩, ⟨areaIndex (4,5,7),false,(249449/500000)⟩, ⟨areaIndex (3,4,7),false,(139199/250000)⟩,
   ⟨areaIndex (2,3,8),false,(94221/200000)⟩, ⟨areaIndex (1,7,8),true,(12367/125000)⟩, ⟨areaIndex (2,7,8),true,(118973/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(128599/1000000)⟩, ⟨areaIndex (4,5,7),true,(77007/500000)⟩, ⟨areaIndex (3,7,8),true,(96987/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(68683/500000)⟩, ⟨areaIndex (0,5,7),false,(599001/1000000)⟩, ⟨areaIndex (2,7,9),true,(81109/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[42, 6, 5, 184, 189, 27, 175],⟨areaIndex (3,7,9),true,(94203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[158, 175, 179, 181, 216, 26, 211],⟨areaIndex (0,7,8),true,(48643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[159, 176, 180, 182, 199, 37, 20],⟨areaIndex (1,8,9),true,(85799/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[160, 177, 181, 183, 148, 17],⟨areaIndex (2,5,8),false,(150363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[161, 178, 182, 184, 193, 36, 34],⟨areaIndex (2,8,9),true,(175887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[162, 179, 183, 185, 4, 33, 174],⟨areaIndex (7,8,9),true,(128419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[8, 178, 14, 186, 32, 219, 216],⟨areaIndex (0,5,8),true,(46531/500000)⟩⟩, .support 33 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (1156/625)⟩ [8, 17] ⟨areaIndex (0,4,5),false,(11529/15625)⟩,
   .regular ⟨.polynomial 12,[8, 6, 12],⟨areaIndex (0,1,8),true,(324951/1000000)⟩⟩, .regular ⟨.polynomial 13,[228, 224, 21],⟨areaIndex (0,2,3),true,(42431/125000)⟩⟩,
   .regular ⟨.polynomial 14,[229, 216, 21],⟨areaIndex (0,2,9),true,(174109/500000)⟩⟩, .regular ⟨.polynomial 16,[206, 8, 181],⟨areaIndex (1,4,9),true,(178799/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(178799/500000)⟩, ⟨areaIndex (0,2,9),true,(174109/500000)⟩, ⟨areaIndex (0,2,3),true,(42431/125000)⟩,
   ⟨areaIndex (0,1,8),true,(324951/1000000)⟩, ⟨areaIndex (0,4,5),false,(11529/15625)⟩, ⟨areaIndex (0,5,8),true,(46531/500000)⟩,
   ⟨areaIndex (7,8,9),true,(128419/1000000)⟩, ⟨areaIndex (2,8,9),true,(175887/1000000)⟩, ⟨areaIndex (2,5,8),false,(150363/250000)⟩,
   ⟨areaIndex (1,8,9),true,(85799/500000)⟩, ⟨areaIndex (0,7,8),true,(48643/500000)⟩, ⟨areaIndex (3,7,9),true,(94203/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 17,[205, 16, 18],⟨areaIndex (1,5,8),true,(64107/200000)⟩⟩, .regular ⟨.polynomial 19,[28, 197, 20],⟨areaIndex (2,4,5),true,(346359/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[200, 9, 184],⟨areaIndex (2,4,9),true,(361887/1000000)⟩⟩, .regular ⟨.polynomial 21,[199, 20, 21],⟨areaIndex (2,5,8),true,(85143/250000)⟩⟩,
   .regular ⟨.polynomial 22,[200, 27, 185],⟨areaIndex (2,5,9),true,(174109/500000)⟩⟩, .regular ⟨.polynomial 23,[197, 25, 189],⟨areaIndex (3,4,7),true,(282987/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[190, 188, 12],⟨areaIndex (4,7,9),true,(314419/1000000)⟩⟩, .regular ⟨.polynomial 34,[209, 194, 208, 197, 22],⟨areaIndex (3,5,9),true,(100473/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[240, 201, 233, 210, 34],⟨areaIndex (0,3,5),true,(187/2000)⟩⟩, .regular ⟨.polynomial 25,[38, 231, 202, 240, 7, 236, 166],⟨areaIndex (0,4,7),true,(120489/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[200, 7, 197, 8, 2, 208, 35],⟨areaIndex (5,8,9),true,(114457/1000000)⟩⟩, .regular ⟨.polynomial 27,[42, 207, 5, 226, 219, 213, 37],⟨areaIndex (1,3,7),true,(67617/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(67617/500000)⟩, ⟨areaIndex (5,8,9),true,(114457/1000000)⟩, ⟨areaIndex (0,4,7),true,(120489/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(187/2000)⟩, ⟨areaIndex (3,5,9),true,(100473/1000000)⟩, ⟨areaIndex (4,7,9),true,(314419/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(282987/1000000)⟩, ⟨areaIndex (2,5,9),true,(174109/500000)⟩, ⟨areaIndex (2,5,8),true,(85143/250000)⟩,
   ⟨areaIndex (2,4,9),true,(361887/1000000)⟩, ⟨areaIndex (2,4,5),true,(346359/1000000)⟩, ⟨areaIndex (1,5,8),true,(64107/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[220, 7, 5, 227, 12, 208, 38],⟨areaIndex (1,7,9),true,(68631/500000)⟩⟩, .regular ⟨.polynomial 29,[223, 195, 203, 13, 12, 204, 181],⟨areaIndex (1,3,8),true,(24081/200000)⟩⟩,
   .regular ⟨.polynomial 30,[216, 196, 204, 11, 10, 205, 182],⟨areaIndex (2,3,8),true,(61541/500000)⟩⟩, .regular ⟨.polynomial 6,[1, 222, 207],⟨areaIndex (1,3,4),true,(61281/200000)⟩⟩,
   .regular ⟨.polynomial 31,[221, 3, 197],⟨areaIndex (1,5,9),true,(161631/500000)⟩⟩, .regular ⟨.polynomial 8,[2, 215, 209],⟨areaIndex (2,3,4),true,(154541/500000)⟩⟩,
   .regular ⟨.polynomial 32,[204, 200, 7],⟨areaIndex (4,5,9),true,(300457/1000000)⟩⟩, .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 44] ⟨areaIndex (2,4,7),true,(20243/200000)⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(345459/500000)⟩⟩, .regular ⟨.polynomial 11,[19],⟨areaIndex (2,3,4),false,(653641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[201, 230, 12, 34, 24, 238, 4],⟨areaIndex (2,3,7),true,(76859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[202, 231, 13, 35, 24, 235, 20],⟨areaIndex (2,7,9),true,(16283/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(16283/100000)⟩, ⟨areaIndex (2,3,7),true,(76859/500000)⟩, ⟨areaIndex (2,3,4),false,(653641/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(345459/500000)⟩, ⟨areaIndex (2,4,7),true,(20243/200000)⟩, ⟨areaIndex (4,5,9),true,(300457/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(154541/500000)⟩, ⟨areaIndex (1,5,9),true,(161631/500000)⟩, ⟨areaIndex (1,3,4),true,(61281/200000)⟩,
   ⟨areaIndex (2,3,8),true,(61541/500000)⟩, ⟨areaIndex (1,3,8),true,(24081/200000)⟩, ⟨areaIndex (1,7,9),true,(68631/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[199, 0, 242, 255, 15, 226, 16],⟨areaIndex (3,5,7),true,(68823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[200, 1, 243, 256, 251, 10, 212],⟨areaIndex (3,7,8),true,(97031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[201, 2, 244, 257, 251, 24, 7],⟨areaIndex (4,5,7),true,(2418/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[202, 3, 245, 258, 32, 23, 16],⟨areaIndex (5,7,8),true,(16137/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[199, 1, 233, 236, 241, 226, 24],⟨areaIndex (2,7,8),true,(119117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 221, 227, 14, 243, 17, 237],⟨areaIndex (1,7,8),true,(99009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 222, 228, 15, 8],⟨areaIndex (2,3,8),false,(467641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[188, 6, 227, 8, 9, 200],⟨areaIndex (3,4,7),false,(55449/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[40, 4, 3, 228, 268, 267, 35],⟨areaIndex (0,1,7),true,(25773/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[41, 5, 4, 229, 234, 25, 220],⟨areaIndex (3,7,9),true,(1181/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, false⟩,[203, 220, 224, 226, 208, 38],⟨areaIndex (0,5,8),false,(717331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[204, 221, 225, 227, 262, 25, 257],⟨areaIndex (0,7,8),true,(97377/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(97377/1000000)⟩, ⟨areaIndex (0,5,8),false,(717331/1000000)⟩, ⟨areaIndex (3,7,9),true,(1181/12500)⟩,
   ⟨areaIndex (0,1,7),true,(25773/200000)⟩, ⟨areaIndex (3,4,7),false,(55449/100000)⟩, ⟨areaIndex (2,3,8),false,(467641/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(99009/1000000)⟩, ⟨areaIndex (2,7,8),true,(119117/1000000)⟩, ⟨areaIndex (5,7,8),true,(16137/125000)⟩,
   ⟨areaIndex (4,5,7),true,(2418/15625)⟩, ⟨areaIndex (3,7,8),true,(97031/1000000)⟩, ⟨areaIndex (3,5,7),true,(68823/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[205, 222, 226, 228, 245, 36, 19],⟨areaIndex (1,8,9),true,(859/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[206, 223, 227, 229, 194, 16],⟨areaIndex (2,5,8),false,(3007/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[207, 224, 228, 230, 239, 35, 33],⟨areaIndex (2,8,9),true,(22057/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[208, 225, 229, 231, 5, 32, 220],⟨areaIndex (7,8,9),true,(128493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[8, 224, 14, 232, 31, 265, 262],⟨areaIndex (0,5,8),true,(93083/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 5, 11],⟨areaIndex (0,1,8),true,(325251/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[273, 269, 19],⟨areaIndex (0,2,3),true,(169859/500000)⟩⟩, .regular ⟨.polynomial 14,[274, 261, 19],⟨areaIndex (0,2,9),true,(34883/100000)⟩⟩,
   .regular ⟨.polynomial 16,[251, 7, 226],⟨areaIndex (1,4,9),true,(1789/5000)⟩⟩, .regular ⟨.polynomial 17,[250, 15, 17],⟨areaIndex (1,5,8),true,(64221/200000)⟩⟩,
   .regular ⟨.polynomial 19,[26, 242, 19],⟨areaIndex (2,4,5),true,(348967/1000000)⟩⟩, .regular ⟨.polynomial 20,[245, 8, 229],⟨areaIndex (2,4,9),true,(45307/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(45307/125000)⟩, ⟨areaIndex (2,4,5),true,(348967/1000000)⟩, ⟨areaIndex (1,5,8),true,(64221/200000)⟩,
   ⟨areaIndex (1,4,9),true,(1789/5000)⟩, ⟨areaIndex (0,2,9),true,(34883/100000)⟩, ⟨areaIndex (0,2,3),true,(169859/500000)⟩,
   ⟨areaIndex (0,1,8),true,(325251/1000000)⟩, ⟨areaIndex (0,5,8),true,(93083/1000000)⟩, ⟨areaIndex (7,8,9),true,(128493/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(22057/125000)⟩, ⟨areaIndex (2,5,8),false,(3007/5000)⟩, ⟨areaIndex (1,8,9),true,(859/5000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[244, 19, 20],⟨areaIndex (2,5,8),true,(341213/1000000)⟩⟩, .regular ⟨.polynomial 22,[245, 25, 230],⟨areaIndex (2,5,9),true,(34883/100000)⟩⟩,
   .regular ⟨.polynomial 23,[242, 24, 234],⟨areaIndex (3,4,7),true,(283031/1000000)⟩⟩, .regular ⟨.polynomial 24,[235, 233, 11],⟨areaIndex (4,7,9),true,(314493/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[254, 239, 253, 242, 21],⟨areaIndex (3,5,9),true,(50609/500000)⟩⟩, .regular ⟨.polynomial 35,[285, 246, 278, 255, 32],⟨areaIndex (0,3,5),true,(11693/125000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 276, 247, 285, 7, 281, 211],⟨areaIndex (0,4,7),true,(120867/1000000)⟩⟩, .regular ⟨.polynomial 26,[245, 7, 242, 8, 2, 253, 33],⟨areaIndex (5,8,9),true,(57811/500000)⟩⟩,
   .regular ⟨.polynomial 27,[40, 252, 5, 271, 264, 258, 35],⟨areaIndex (1,3,7),true,(13533/100000)⟩⟩, .regular ⟨.polynomial 28,[265, 7, 5, 272, 12, 253, 36],⟨areaIndex (1,7,9),true,(68723/500000)⟩⟩,
   .regular ⟨.polynomial 29,[268, 240, 248, 13, 12, 249, 226],⟨areaIndex (1,3,8),true,(12049/100000)⟩⟩, .regular ⟨.polynomial 30,[261, 241, 249, 11, 10, 250, 227],⟨areaIndex (2,3,8),true,(24643/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(24643/200000)⟩, ⟨areaIndex (1,3,8),true,(12049/100000)⟩, ⟨areaIndex (1,7,9),true,(68723/500000)⟩,
   ⟨areaIndex (1,3,7),true,(13533/100000)⟩, ⟨areaIndex (5,8,9),true,(57811/500000)⟩, ⟨areaIndex (0,4,7),true,(120867/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(11693/125000)⟩, ⟨areaIndex (3,5,9),true,(50609/500000)⟩, ⟨areaIndex (4,7,9),true,(314493/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(283031/1000000)⟩, ⟨areaIndex (2,5,9),true,(34883/100000)⟩, ⟨areaIndex (2,5,8),true,(341213/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 6,[1, 267, 252],⟨areaIndex (1,3,4),true,(30649/100000)⟩⟩, .regular ⟨.polynomial 31,[266, 3, 242],⟨areaIndex (1,5,9),true,(161723/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 260, 254],⟨areaIndex (2,3,4),true,(61843/200000)⟩⟩, .regular ⟨.polynomial 32,[249, 245, 7],⟨areaIndex (4,5,9),true,(150811/500000)⟩⟩,
   .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 42] ⟨areaIndex (2,4,7),true,(102189/1000000)⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(138157/200000)⟩⟩,
   .regular ⟨.polynomial 11,[19],⟨areaIndex (2,3,4),false,(651033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[246, 275, 12, 34, 24, 283, 4],⟨areaIndex (2,3,7),true,(38451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[247, 276, 13, 35, 24, 280, 20],⟨areaIndex (2,7,9),true,(163029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[218, 39, 33, 36, 247, 34],⟨areaIndex (0,5,7),false,(596433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[245, 1, 288, 301, 16, 272, 17],⟨areaIndex (3,5,7),true,(68889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[246, 2, 289, 302, 297, 11, 258],⟨areaIndex (3,7,8),true,(12131/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(12131/125000)⟩, ⟨areaIndex (3,5,7),true,(68889/500000)⟩, ⟨areaIndex (0,5,7),false,(596433/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(163029/1000000)⟩, ⟨areaIndex (2,3,7),true,(38451/250000)⟩, ⟨areaIndex (2,3,4),false,(651033/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(138157/200000)⟩, ⟨areaIndex (2,4,7),true,(102189/1000000)⟩, ⟨areaIndex (4,5,9),true,(150811/500000)⟩,
   ⟨areaIndex (2,3,4),true,(61843/200000)⟩, ⟨areaIndex (1,5,9),true,(161723/500000)⟩, ⟨areaIndex (1,3,4),true,(30649/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[247, 3, 290, 303, 297, 25, 8],⟨areaIndex (4,5,7),true,(155257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[248, 4, 291, 304, 32, 24, 17],⟨areaIndex (5,7,8),true,(64677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[245, 1, 279, 282, 287, 272, 25],⟨areaIndex (2,7,8),true,(7449/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 267, 273, 15, 289, 18, 283],⟨areaIndex (1,7,8),true,(49523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 268, 274, 16, 9],⟨areaIndex (2,3,8),false,(465033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[234, 6, 273, 9, 10, 246],⟨areaIndex (3,4,7),false,(276383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 5, 274, 13, 12],⟨areaIndex (4,5,7),false,(123899/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[41, 5, 4, 275, 315, 314, 37],⟨areaIndex (0,1,7),true,(25783/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[42, 6, 5, 276, 281, 27, 267],⟨areaIndex (3,7,9),true,(23657/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[250, 267, 271, 273, 308, 26, 303],⟨areaIndex (0,7,8),true,(97437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[251, 268, 272, 274, 291, 37, 20],⟨areaIndex (1,8,9),true,(171861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[252, 269, 273, 275, 240, 17],⟨areaIndex (2,5,8),false,(601379/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(601379/1000000)⟩, ⟨areaIndex (1,8,9),true,(171861/1000000)⟩, ⟨areaIndex (0,7,8),true,(97437/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(23657/250000)⟩, ⟨areaIndex (0,1,7),true,(25783/200000)⟩, ⟨areaIndex (4,5,7),false,(123899/250000)⟩,
   ⟨areaIndex (3,4,7),false,(276383/500000)⟩, ⟨areaIndex (2,3,8),false,(465033/1000000)⟩, ⟨areaIndex (1,7,8),true,(49523/500000)⟩,
   ⟨areaIndex (2,7,8),true,(7449/62500)⟩, ⟨areaIndex (5,7,8),true,(64677/500000)⟩, ⟨areaIndex (4,5,7),true,(155257/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[253, 270, 274, 276, 285, 36, 34],⟨areaIndex (2,8,9),true,(44161/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[254, 271, 275, 277, 4, 33, 266],⟨areaIndex (7,8,9),true,(128529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[8, 270, 14, 278, 32, 311, 308],⟨areaIndex (0,5,8),true,(93091/1000000)⟩⟩, .support 33 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (1156/625)⟩ [8, 17] ⟨areaIndex (0,4,5),false,(731471/1000000)⟩,
   .regular ⟨.polynomial 12,[8, 6, 12],⟨areaIndex (0,1,8),true,(162699/500000)⟩⟩, .regular ⟨.polynomial 13,[320, 316, 21],⟨areaIndex (0,2,3),true,(84951/250000)⟩⟩,
   .regular ⟨.polynomial 14,[321, 308, 21],⟨areaIndex (0,2,9),true,(349029/1000000)⟩⟩, .regular ⟨.polynomial 16,[298, 8, 273],⟨areaIndex (1,4,9),true,(357861/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[297, 16, 18],⟨areaIndex (1,5,8),true,(1607/5000)⟩⟩, .regular ⟨.polynomial 19,[28, 289, 20],⟨areaIndex (2,4,5),true,(175223/500000)⟩⟩,
   .regular ⟨.polynomial 20,[292, 9, 276],⟨areaIndex (2,4,9),true,(90661/250000)⟩⟩, .regular ⟨.polynomial 21,[291, 20, 21],⟨areaIndex (2,5,8),true,(170769/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(170769/500000)⟩, ⟨areaIndex (2,4,9),true,(90661/250000)⟩, ⟨areaIndex (2,4,5),true,(175223/500000)⟩,
   ⟨areaIndex (1,5,8),true,(1607/5000)⟩, ⟨areaIndex (1,4,9),true,(357861/1000000)⟩, ⟨areaIndex (0,2,9),true,(349029/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(84951/250000)⟩, ⟨areaIndex (0,1,8),true,(162699/500000)⟩, ⟨areaIndex (0,4,5),false,(731471/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(93091/1000000)⟩, ⟨areaIndex (7,8,9),true,(128529/1000000)⟩, ⟨areaIndex (2,8,9),true,(44161/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 22,[292, 27, 277],⟨areaIndex (2,5,9),true,(349029/1000000)⟩⟩, .regular ⟨.polynomial 23,[289, 25, 281],⟨areaIndex (3,4,7),true,(35381/125000)⟩⟩,
   .regular ⟨.polynomial 24,[282, 280, 12],⟨areaIndex (4,7,9),true,(314529/1000000)⟩⟩, .regular ⟨.polynomial 34,[301, 286, 300, 289, 22],⟨areaIndex (3,5,9),true,(20357/200000)⟩⟩,
   .regular ⟨.polynomial 35,[332, 293, 325, 302, 34],⟨areaIndex (0,3,5),true,(46781/500000)⟩⟩, .regular ⟨.polynomial 25,[38, 323, 294, 332, 7, 328, 258],⟨areaIndex (0,4,7),true,(4843/40000)⟩⟩,
   .regular ⟨.polynomial 26,[292, 7, 289, 8, 2, 300, 35],⟨areaIndex (5,8,9),true,(29101/250000)⟩⟩, .regular ⟨.polynomial 27,[42, 299, 5, 318, 311, 305, 37],⟨areaIndex (1,3,7),true,(13537/100000)⟩⟩,
   .regular ⟨.polynomial 28,[312, 7, 5, 319, 12, 300, 38],⟨areaIndex (1,7,9),true,(137513/1000000)⟩⟩, .regular ⟨.polynomial 29,[315, 287, 295, 13, 12, 296, 273],⟨areaIndex (1,3,8),true,(120529/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[308, 288, 296, 11, 10, 297, 274],⟨areaIndex (2,3,8),true,(123271/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 314, 299],⟨areaIndex (1,3,4),true,(306529/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(306529/1000000)⟩, ⟨areaIndex (2,3,8),true,(123271/1000000)⟩, ⟨areaIndex (1,3,8),true,(120529/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(137513/1000000)⟩, ⟨areaIndex (1,3,7),true,(13537/100000)⟩, ⟨areaIndex (5,8,9),true,(29101/250000)⟩,
   ⟨areaIndex (0,4,7),true,(4843/40000)⟩, ⟨areaIndex (0,3,5),true,(46781/500000)⟩, ⟨areaIndex (3,5,9),true,(20357/200000)⟩,
   ⟨areaIndex (4,7,9),true,(314529/1000000)⟩, ⟨areaIndex (3,4,7),true,(35381/125000)⟩, ⟨areaIndex (2,5,9),true,(349029/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[313, 3, 289],⟨areaIndex (1,5,9),true,(323513/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 307, 301],⟨areaIndex (2,3,4),true,(309271/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[296, 292, 7],⟨areaIndex (4,5,9),true,(75601/250000)⟩⟩, .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 44] ⟨areaIndex (2,4,7),true,(102917/1000000)⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(690729/1000000)⟩⟩, .regular ⟨.polynomial 11,[19],⟨areaIndex (2,3,4),false,(324777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[293, 322, 12, 34, 24, 330, 4],⟨areaIndex (2,3,7),true,(30767/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[294, 323, 13, 35, 24, 327, 20],⟨areaIndex (2,7,9),true,(20387/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[291, 0, 334, 347, 15, 318, 16],⟨areaIndex (3,5,7),true,(137867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[292, 1, 335, 348, 343, 10, 304],⟨areaIndex (3,7,8),true,(3033/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[293, 2, 336, 349, 343, 24, 7],⟨areaIndex (4,5,7),true,(3889/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[294, 3, 337, 350, 32, 23, 16],⟨areaIndex (5,7,8),true,(32377/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(32377/250000)⟩, ⟨areaIndex (4,5,7),true,(3889/25000)⟩, ⟨areaIndex (3,7,8),true,(3033/31250)⟩,
   ⟨areaIndex (3,5,7),true,(137867/1000000)⟩, ⟨areaIndex (2,7,9),true,(20387/125000)⟩, ⟨areaIndex (2,3,7),true,(30767/200000)⟩,
   ⟨areaIndex (2,3,4),false,(324777/500000)⟩, ⟨areaIndex (2,4,5),false,(690729/1000000)⟩, ⟨areaIndex (2,4,7),true,(102917/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(75601/250000)⟩, ⟨areaIndex (2,3,4),true,(309271/1000000)⟩, ⟨areaIndex (1,5,9),true,(323513/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[291, 1, 325, 328, 333, 318, 24],⟨areaIndex (2,7,8),true,(59609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 313, 319, 14, 335, 17, 329],⟨areaIndex (1,7,8),true,(49533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 314, 320, 15, 8],⟨areaIndex (2,3,8),false,(231777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[280, 6, 319, 8, 9, 292],⟨areaIndex (3,4,7),false,(551791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[40, 4, 3, 320, 360, 359, 35],⟨areaIndex (0,1,7),true,(128939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[41, 5, 4, 321, 326, 25, 312],⟨areaIndex (3,7,9),true,(94741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, false⟩,[295, 312, 316, 318, 300, 38],⟨areaIndex (0,5,8),false,(358157/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[296, 313, 317, 319, 354, 25, 349],⟨areaIndex (0,7,8),true,(9747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[297, 314, 318, 320, 337, 36, 19],⟨areaIndex (1,8,9),true,(171881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[298, 315, 319, 321, 286, 16],⟨areaIndex (2,5,8),false,(60137/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[299, 316, 320, 322, 331, 35, 33],⟨areaIndex (2,8,9),true,(88353/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[300, 317, 321, 323, 5, 32, 312],⟨areaIndex (7,8,9),true,(16069/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(16069/125000)⟩, ⟨areaIndex (2,8,9),true,(88353/500000)⟩, ⟨areaIndex (2,5,8),false,(60137/100000)⟩,
   ⟨areaIndex (1,8,9),true,(171881/1000000)⟩, ⟨areaIndex (0,7,8),true,(9747/100000)⟩, ⟨areaIndex (0,5,8),false,(358157/500000)⟩,
   ⟨areaIndex (3,7,9),true,(94741/1000000)⟩, ⟨areaIndex (0,1,7),true,(128939/1000000)⟩, ⟨areaIndex (3,4,7),false,(551791/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(231777/500000)⟩, ⟨areaIndex (1,7,8),true,(49533/500000)⟩, ⟨areaIndex (2,7,8),true,(59609/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[8, 316, 14, 324, 31, 357, 354],⟨areaIndex (0,5,8),true,(46547/500000)⟩⟩, .regular ⟨.polynomial 12,[8, 5, 11],⟨areaIndex (0,1,8),true,(13019/40000)⟩⟩,
   .regular ⟨.polynomial 13,[365, 361, 19],⟨areaIndex (0,2,3),true,(67967/200000)⟩⟩, .regular ⟨.polynomial 14,[366, 353, 19],⟨areaIndex (0,2,9),true,(43637/125000)⟩⟩,
   .regular ⟨.polynomial 16,[343, 7, 318],⟨areaIndex (1,4,9),true,(357881/1000000)⟩⟩, .regular ⟨.polynomial 17,[342, 15, 17],⟨areaIndex (1,5,8),true,(160787/500000)⟩⟩,
   .regular ⟨.polynomial 19,[26, 334, 19],⟨areaIndex (2,4,5),true,(351477/1000000)⟩⟩, .regular ⟨.polynomial 20,[337, 8, 321],⟨areaIndex (2,4,9),true,(181353/500000)⟩⟩,
   .regular ⟨.polynomial 21,[336, 19, 20],⟨areaIndex (2,5,8),true,(170863/500000)⟩⟩, .regular ⟨.polynomial 22,[337, 25, 322],⟨areaIndex (2,5,9),true,(43637/125000)⟩⟩,
   .regular ⟨.polynomial 23,[334, 24, 326],⟨areaIndex (3,4,7),true,(17691/62500)⟩⟩, .regular ⟨.polynomial 24,[327, 325, 11],⟨areaIndex (4,7,9),true,(39319/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(39319/125000)⟩, ⟨areaIndex (3,4,7),true,(17691/62500)⟩, ⟨areaIndex (2,5,9),true,(43637/125000)⟩,
   ⟨areaIndex (2,5,8),true,(170863/500000)⟩, ⟨areaIndex (2,4,9),true,(181353/500000)⟩, ⟨areaIndex (2,4,5),true,(351477/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(160787/500000)⟩, ⟨areaIndex (1,4,9),true,(357881/1000000)⟩, ⟨areaIndex (0,2,9),true,(43637/125000)⟩,
   ⟨areaIndex (0,2,3),true,(67967/200000)⟩, ⟨areaIndex (0,1,8),true,(13019/40000)⟩, ⟨areaIndex (0,5,8),true,(46547/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 34,[346, 331, 345, 334, 21],⟨areaIndex (3,5,9),true,(10211/100000)⟩⟩, .regular ⟨.polynomial 35,[377, 338, 370, 347, 32],⟨areaIndex (0,3,5),true,(9357/100000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 368, 339, 377, 7, 373, 303],⟨areaIndex (0,4,7),true,(24243/200000)⟩⟩, .regular ⟨.polynomial 26,[337, 7, 334, 8, 2, 345, 33],⟨areaIndex (5,8,9),true,(14609/125000)⟩⟩,
   .regular ⟨.polynomial 27,[40, 344, 5, 363, 356, 350, 35],⟨areaIndex (1,3,7),true,(135387/1000000)⟩⟩, .regular ⟨.polynomial 28,[357, 7, 5, 364, 12, 345, 36],⟨areaIndex (1,7,9),true,(137539/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[360, 332, 340, 13, 12, 341, 318],⟨areaIndex (1,3,8),true,(2411/20000)⟩⟩, .regular ⟨.polynomial 30,[353, 333, 341, 11, 10, 342, 319],⟨areaIndex (2,3,8),true,(123299/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 359, 344],⟨areaIndex (1,3,4),true,(6131/20000)⟩⟩, .regular ⟨.polynomial 31,[358, 3, 334],⟨areaIndex (1,5,9),true,(323539/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 352, 346],⟨areaIndex (2,3,4),true,(309299/1000000)⟩⟩, .regular ⟨.polynomial 32,[341, 337, 7],⟨areaIndex (4,5,9),true,(37859/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(37859/125000)⟩, ⟨areaIndex (2,3,4),true,(309299/1000000)⟩, ⟨areaIndex (1,5,9),true,(323539/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(6131/20000)⟩, ⟨areaIndex (2,3,8),true,(123299/1000000)⟩, ⟨areaIndex (1,3,8),true,(2411/20000)⟩,
   ⟨areaIndex (1,7,9),true,(137539/1000000)⟩, ⟨areaIndex (1,3,7),true,(135387/1000000)⟩, ⟨areaIndex (5,8,9),true,(14609/125000)⟩,
   ⟨areaIndex (0,4,7),true,(24243/200000)⟩, ⟨areaIndex (0,3,5),true,(9357/100000)⟩, ⟨areaIndex (3,5,9),true,(10211/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 42] ⟨areaIndex (2,4,7),true,(103329/1000000)⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(690701/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19],⟨areaIndex (2,3,4),false,(648523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[338, 367, 12, 34, 24, 375, 4],⟨areaIndex (2,3,7),true,(153849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[339, 368, 13, 35, 24, 372, 20],⟨areaIndex (2,7,9),true,(163121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[310, 39, 33, 36, 339, 34],⟨areaIndex (0,5,7),false,(148901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[337, 1, 380, 393, 16, 364, 17],⟨areaIndex (3,5,7),true,(137917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[338, 2, 381, 394, 389, 11, 350],⟨areaIndex (3,7,8),true,(4853/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[339, 3, 382, 395, 389, 25, 8],⟨areaIndex (4,5,7),true,(155761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[340, 4, 383, 396, 32, 24, 17],⟨areaIndex (5,7,8),true,(64799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[337, 1, 371, 374, 379, 364, 25],⟨areaIndex (2,7,8),true,(59619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 359, 365, 15, 381, 18, 375],⟨areaIndex (1,7,8),true,(49539/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(49539/500000)⟩, ⟨areaIndex (2,7,8),true,(59619/500000)⟩, ⟨areaIndex (5,7,8),true,(64799/500000)⟩,
   ⟨areaIndex (4,5,7),true,(155761/1000000)⟩, ⟨areaIndex (3,7,8),true,(4853/50000)⟩, ⟨areaIndex (3,5,7),true,(137917/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(148901/250000)⟩, ⟨areaIndex (2,7,9),true,(163121/1000000)⟩, ⟨areaIndex (2,3,7),true,(153849/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(648523/1000000)⟩, ⟨areaIndex (2,4,5),false,(690701/1000000)⟩, ⟨areaIndex (2,4,7),true,(103329/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 360, 366, 16, 9],⟨areaIndex (2,3,8),false,(462523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[326, 6, 365, 9, 10, 338],⟨areaIndex (3,4,7),false,(551111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 5, 366, 13, 12],⟨areaIndex (4,5,7),false,(123593/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[41, 5, 4, 367, 407, 406, 37],⟨areaIndex (0,1,7),true,(128951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[42, 6, 5, 368, 373, 27, 359],⟨areaIndex (3,7,9),true,(47403/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[342, 359, 363, 365, 400, 26, 395],⟨areaIndex (0,7,8),true,(24373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[343, 360, 364, 366, 383, 37, 20],⟨areaIndex (1,8,9),true,(171889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[344, 361, 365, 367, 332, 17],⟨areaIndex (2,5,8),false,(300683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[345, 362, 366, 368, 377, 36, 34],⟨areaIndex (2,8,9),true,(176727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[346, 363, 367, 369, 4, 33, 358],⟨areaIndex (7,8,9),true,(64283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[8, 362, 14, 370, 32, 403, 400],⟨areaIndex (0,5,8),true,(11637/125000)⟩⟩, .support 33 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (1156/625)⟩ [8, 17] ⟨areaIndex (0,4,5),false,(364591/500000)⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(364591/500000)⟩, ⟨areaIndex (0,5,8),true,(11637/125000)⟩, ⟨areaIndex (7,8,9),true,(64283/500000)⟩,
   ⟨areaIndex (2,8,9),true,(176727/1000000)⟩, ⟨areaIndex (2,5,8),false,(300683/500000)⟩, ⟨areaIndex (1,8,9),true,(171889/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(24373/250000)⟩, ⟨areaIndex (3,7,9),true,(47403/500000)⟩, ⟨areaIndex (0,1,7),true,(128951/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(123593/250000)⟩, ⟨areaIndex (3,4,7),false,(551111/1000000)⟩, ⟨areaIndex (2,3,8),false,(462523/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 12,[8, 6, 12],⟨areaIndex (0,1,8),true,(325521/1000000)⟩⟩, .regular ⟨.polynomial 13,[412, 408, 21],⟨areaIndex (0,2,3),true,(339849/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[413, 400, 21],⟨areaIndex (0,2,9),true,(349121/1000000)⟩⟩, .regular ⟨.polynomial 16,[390, 8, 365],⟨areaIndex (1,4,9),true,(357889/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[389, 16, 18],⟨areaIndex (1,5,8),true,(80419/250000)⟩⟩, .regular ⟨.polynomial 19,[28, 381, 20],⟨areaIndex (2,4,5),true,(35209/100000)⟩⟩,
   .regular ⟨.polynomial 20,[384, 9, 368],⟨areaIndex (2,4,9),true,(362727/1000000)⟩⟩, .regular ⟨.polynomial 21,[383, 20, 21],⟨areaIndex (2,5,8),true,(85459/250000)⟩⟩,
   .regular ⟨.polynomial 22,[384, 27, 369],⟨areaIndex (2,5,9),true,(349121/1000000)⟩⟩, .regular ⟨.polynomial 23,[381, 25, 373],⟨areaIndex (3,4,7),true,(14153/50000)⟩⟩,
   .regular ⟨.polynomial 24,[374, 372, 12],⟨areaIndex (4,7,9),true,(157283/500000)⟩⟩, .regular ⟨.polynomial 34,[393, 378, 392, 381, 22],⟨areaIndex (3,5,9),true,(51169/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(51169/500000)⟩, ⟨areaIndex (4,7,9),true,(157283/500000)⟩, ⟨areaIndex (3,4,7),true,(14153/50000)⟩,
   ⟨areaIndex (2,5,9),true,(349121/1000000)⟩, ⟨areaIndex (2,5,8),true,(85459/250000)⟩, ⟨areaIndex (2,4,9),true,(362727/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(35209/100000)⟩, ⟨areaIndex (1,5,8),true,(80419/250000)⟩, ⟨areaIndex (1,4,9),true,(357889/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(349121/1000000)⟩, ⟨areaIndex (0,2,3),true,(339849/1000000)⟩, ⟨areaIndex (0,1,8),true,(325521/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[37, 414, 385, 423, 6, 419, 349],⟨areaIndex (0,4,7),true,(60649/500000)⟩⟩, .regular ⟨.polynomial 26,[383, 6, 380, 7, 1, 391, 34],⟨areaIndex (5,8,9),true,(58591/500000)⟩⟩,
   .regular ⟨.polynomial 27,[41, 390, 4, 409, 402, 396, 36],⟨areaIndex (1,3,7),true,(33849/250000)⟩⟩, .regular ⟨.polynomial 28,[403, 6, 4, 410, 11, 391, 37],⟨areaIndex (1,7,9),true,(2751/20000)⟩⟩,
   .regular ⟨.polynomial 29,[406, 378, 386, 12, 11, 387, 364],⟨areaIndex (1,3,8),true,(60281/500000)⟩⟩, .regular ⟨.polynomial 30,[399, 379, 387, 10, 9, 388, 365],⟨areaIndex (2,3,8),true,(123313/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 405, 390],⟨areaIndex (1,3,4),true,(153281/500000)⟩⟩, .regular ⟨.polynomial 31,[404, 3, 380],⟨areaIndex (1,5,9),true,(6471/20000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 398, 392],⟨areaIndex (2,3,4),true,(309313/1000000)⟩⟩, .regular ⟨.polynomial 32,[387, 383, 7],⟨areaIndex (4,5,9),true,(151591/500000)⟩⟩,
   .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [12, 43] ⟨areaIndex (2,4,7),true,(1619/15625)⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(690687/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(690687/1000000)⟩, ⟨areaIndex (2,4,7),true,(1619/15625)⟩, ⟨areaIndex (4,5,9),true,(151591/500000)⟩,
   ⟨areaIndex (2,3,4),true,(309313/1000000)⟩, ⟨areaIndex (1,5,9),true,(6471/20000)⟩, ⟨areaIndex (1,3,4),true,(153281/500000)⟩,
   ⟨areaIndex (2,3,8),true,(123313/1000000)⟩, ⟨areaIndex (1,3,8),true,(60281/500000)⟩, ⟨areaIndex (1,7,9),true,(2751/20000)⟩,
   ⟨areaIndex (1,3,7),true,(33849/250000)⟩, ⟨areaIndex (5,8,9),true,(58591/500000)⟩, ⟨areaIndex (0,4,7),true,(60649/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 11,[18],⟨areaIndex (2,3,4),false,(64791/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[384, 413, 12, 33, 23, 421, 4],⟨areaIndex (2,3,7),true,(2404/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[385, 414, 13, 34, 23, 418, 19],⟨areaIndex (2,7,9),true,(163131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[382, 0, 425, 438, 433, 9, 394],⟨areaIndex (3,7,8),true,(48531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[383, 1, 426, 439, 433, 22, 6],⟨areaIndex (4,5,7),true,(31177/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[384, 2, 427, 440, 30, 21, 15],⟨areaIndex (5,7,8),true,(16207/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[381, 1, 415, 418, 423, 408, 22],⟨areaIndex (2,7,8),true,(477/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 403, 409, 13, 425, 16, 419],⟨areaIndex (1,7,8),true,(19817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 404, 410, 14, 7],⟨areaIndex (2,3,8),false,(46191/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[37, 3, 2, 409, 449, 448, 32],⟨areaIndex (0,1,7),true,(64479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[38, 4, 3, 410, 415, 22, 401],⟨areaIndex (3,7,9),true,(94851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, false⟩,[384, 401, 405, 407, 389, 35],⟨areaIndex (0,5,8),false,(715949/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(715949/1000000)⟩, ⟨areaIndex (3,7,9),true,(94851/1000000)⟩, ⟨areaIndex (0,1,7),true,(64479/500000)⟩,
   ⟨areaIndex (2,3,8),false,(46191/100000)⟩, ⟨areaIndex (1,7,8),true,(19817/200000)⟩, ⟨areaIndex (2,7,8),true,(477/4000)⟩,
   ⟨areaIndex (5,7,8),true,(16207/125000)⟩, ⟨areaIndex (4,5,7),true,(31177/200000)⟩, ⟨areaIndex (3,7,8),true,(48531/500000)⟩,
   ⟨areaIndex (2,7,9),true,(163131/1000000)⟩, ⟨areaIndex (2,3,7),true,(2404/15625)⟩, ⟨areaIndex (2,3,4),false,(64791/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[385, 402, 406, 408, 443, 23, 438],⟨areaIndex (0,7,8),true,(48753/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[386, 403, 407, 409, 426, 33, 17],⟨areaIndex (1,8,9),true,(42973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[387, 404, 408, 410, 375, 14],⟨areaIndex (2,5,8),false,(150341/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[388, 405, 409, 411, 420, 32, 30],⟨areaIndex (2,8,9),true,(88367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[389, 406, 410, 412, 5, 29, 401],⟨areaIndex (7,8,9),true,(2009/15625)⟩⟩, .regular ⟨.polynomial 12,[7, 4, 9],⟨areaIndex (0,1,8),true,(325549/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[453, 449, 16],⟨areaIndex (0,2,3),true,(21241/62500)⟩⟩, .regular ⟨.polynomial 37,[454, 6, 12],⟨areaIndex (0,2,8),true,(77439/250000)⟩⟩,
   .regular ⟨.polynomial 14,[455, 442, 17],⟨areaIndex (0,2,9),true,(349131/1000000)⟩⟩, .regular ⟨.polynomial 38,[433, 430, 16],⟨areaIndex (1,4,5),true,(68377/200000)⟩⟩,
   .regular ⟨.polynomial 16,[433, 8, 408],⟨areaIndex (1,4,9),true,(89473/250000)⟩⟩, .regular ⟨.polynomial 17,[432, 15, 17],⟨areaIndex (1,5,8),true,(321741/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(321741/1000000)⟩, ⟨areaIndex (1,4,9),true,(89473/250000)⟩, ⟨areaIndex (1,4,5),true,(68377/200000)⟩,
   ⟨areaIndex (0,2,9),true,(349131/1000000)⟩, ⟨areaIndex (0,2,8),true,(77439/250000)⟩, ⟨areaIndex (0,2,3),true,(21241/62500)⟩,
   ⟨areaIndex (0,1,8),true,(325549/1000000)⟩, ⟨areaIndex (7,8,9),true,(2009/15625)⟩, ⟨areaIndex (2,8,9),true,(88367/500000)⟩,
   ⟨areaIndex (2,5,8),false,(150341/250000)⟩, ⟨areaIndex (1,8,9),true,(42973/250000)⟩, ⟨areaIndex (0,7,8),true,(48753/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 19,[25, 424, 19],⟨areaIndex (2,4,5),true,(352501/1000000)⟩⟩, .regular ⟨.polynomial 20,[427, 9, 411],⟨areaIndex (2,4,9),true,(181367/500000)⟩⟩,
   .regular ⟨.polynomial 21,[426, 19, 20],⟨areaIndex (2,5,8),true,(170953/500000)⟩⟩, .regular ⟨.polynomial 22,[427, 24, 412],⟨areaIndex (2,5,9),true,(349131/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[424, 24, 416],⟨areaIndex (3,4,7),true,(141531/500000)⟩⟩, .regular ⟨.polynomial 24,[417, 415, 12],⟨areaIndex (4,7,9),true,(19661/62500)⟩⟩,
   .regular ⟨.polynomial 34,[436, 421, 435, 424, 21],⟨areaIndex (3,5,9),true,(102473/1000000)⟩⟩, .regular ⟨.polynomial 35,[467, 428, 460, 437, 31],⟨areaIndex (0,3,5),true,(11697/125000)⟩⟩,
   .regular ⟨.polynomial 25,[35, 458, 429, 467, 7, 463, 393],⟨areaIndex (0,4,7),true,(121353/1000000)⟩⟩, .regular ⟨.polynomial 26,[427, 7, 424, 8, 2, 435, 32],⟨areaIndex (5,8,9),true,(29343/250000)⟩⟩,
   .regular ⟨.polynomial 27,[39, 434, 5, 453, 446, 440, 34],⟨areaIndex (1,3,7),true,(135401/1000000)⟩⟩, .regular ⟨.polynomial 29,[449, 421, 429, 12, 11, 430, 407],⟨areaIndex (1,3,8),true,(12057/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(12057/100000)⟩, ⟨areaIndex (1,3,7),true,(135401/1000000)⟩, ⟨areaIndex (5,8,9),true,(29343/250000)⟩,
   ⟨areaIndex (0,4,7),true,(121353/1000000)⟩, ⟨areaIndex (0,3,5),true,(11697/125000)⟩, ⟨areaIndex (3,5,9),true,(102473/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(19661/62500)⟩, ⟨areaIndex (3,4,7),true,(141531/500000)⟩, ⟨areaIndex (2,5,9),true,(349131/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(170953/500000)⟩, ⟨areaIndex (2,4,9),true,(181367/500000)⟩, ⟨areaIndex (2,4,5),true,(352501/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 30,[442, 422, 430, 10, 9, 431, 408],⟨areaIndex (2,3,8),true,(61661/500000)⟩⟩, .regular ⟨.polynomial 39,[472, 4, 38],⟨areaIndex (0,2,4),true,(317969/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 449, 434],⟨areaIndex (1,3,4),true,(30657/100000)⟩⟩, .regular ⟨.polynomial 8,[2, 441, 435],⟨areaIndex (2,3,4),true,(154661/500000)⟩⟩,
   .regular ⟨.polynomial 32,[430, 426, 6],⟨areaIndex (4,5,9),true,(75843/250000)⟩⟩, .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [12, 40] ⟨areaIndex (2,4,7),true,(51893/500000)⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(345339/500000)⟩⟩, .regular ⟨.polynomial 11,[18],⟨areaIndex (2,3,4),false,(647499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[427, 456, 11, 34, 25, 464, 4],⟨areaIndex (2,3,7),true,(7693/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[428, 457, 12, 35, 24, 461, 19],⟨areaIndex (2,7,9),true,(2549/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[399, 38, 33, 36, 428, 34],⟨areaIndex (0,5,7),false,(595307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[426, 1, 469, 482, 15, 453, 16],⟨areaIndex (3,5,7),true,(13797/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(13797/100000)⟩, ⟨areaIndex (0,5,7),false,(595307/1000000)⟩, ⟨areaIndex (2,7,9),true,(2549/15625)⟩,
   ⟨areaIndex (2,3,7),true,(7693/50000)⟩, ⟨areaIndex (2,3,4),false,(647499/1000000)⟩, ⟨areaIndex (2,4,5),false,(345339/500000)⟩,
   ⟨areaIndex (2,4,7),true,(51893/500000)⟩, ⟨areaIndex (4,5,9),true,(75843/250000)⟩, ⟨areaIndex (2,3,4),true,(154661/500000)⟩,
   ⟨areaIndex (1,3,4),true,(30657/100000)⟩, ⟨areaIndex (0,2,4),true,(317969/1000000)⟩, ⟨areaIndex (2,3,8),true,(61661/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[427, 2, 470, 483, 478, 11, 439],⟨areaIndex (3,7,8),true,(97063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[428, 3, 471, 484, 478, 24, 8],⟨areaIndex (4,5,7),true,(31193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[429, 4, 472, 485, 75, 23, 16],⟨areaIndex (5,7,8),true,(129691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[426, 1, 460, 463, 468, 453, 24],⟨areaIndex (2,7,8),true,(119257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 448, 454, 15, 470, 17, 464],⟨areaIndex (1,7,8),true,(9909/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 449, 455, 16, 9],⟨areaIndex (2,3,8),false,(461499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[415, 6, 454, 9, 10, 427],⟨areaIndex (3,4,7),false,(550437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 5, 455, 13, 12],⟨areaIndex (4,5,7),false,(123473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[41, 5, 4, 456, 496, 495, 38],⟨areaIndex (0,1,7),true,(128963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[42, 6, 5, 457, 462, 26, 448],⟨areaIndex (3,7,9),true,(47439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[431, 448, 452, 454, 489, 25, 484],⟨areaIndex (0,7,8),true,(48757/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[432, 449, 453, 455, 420, 16],⟨areaIndex (2,5,8),false,(300681/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(300681/500000)⟩, ⟨areaIndex (0,7,8),true,(48757/500000)⟩, ⟨areaIndex (3,7,9),true,(47439/500000)⟩,
   ⟨areaIndex (0,1,7),true,(128963/1000000)⟩, ⟨areaIndex (4,5,7),false,(123473/250000)⟩, ⟨areaIndex (3,4,7),false,(550437/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(461499/1000000)⟩, ⟨areaIndex (1,7,8),true,(9909/100000)⟩, ⟨areaIndex (2,7,8),true,(119257/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(129691/1000000)⟩, ⟨areaIndex (4,5,7),true,(31193/200000)⟩, ⟨areaIndex (3,7,8),true,(97063/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[433, 450, 454, 456, 465, 34, 32],⟨areaIndex (2,8,9),true,(176737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[434, 451, 455, 457, 3, 31, 446],⟨areaIndex (7,8,9),true,(64291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 450, 13, 458, 30, 491, 488],⟨areaIndex (0,5,8),true,(93097/1000000)⟩⟩, .support 33 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (1156/625)⟩ [7, 16] ⟨areaIndex (0,4,5),false,(728301/1000000)⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(728301/1000000)⟩, ⟨areaIndex (0,5,8),true,(93097/1000000)⟩, ⟨areaIndex (7,8,9),true,(64291/500000)⟩,
   ⟨areaIndex (2,8,9),true,(176737/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(128963/1000000)⟩, ⟨areaIndex (0,2,4),true,(317969/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(77439/250000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(11697/125000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(728301/1000000)⟩, ⟨areaIndex (0,4,7),true,(121353/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93097/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(48757/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(30657/100000)⟩, ⟨areaIndex (1,3,7),true,(135401/1000000)⟩, ⟨areaIndex (1,4,5),true,(68377/200000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(89473/250000)⟩, ⟨areaIndex (1,7,8),true,(9909/100000)⟩,
   ⟨areaIndex (2,3,4),true,(154661/500000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,8),false,(461499/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(352501/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(345339/500000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(181367/500000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(170953/500000)⟩, ⟨areaIndex (2,5,8),false,(300681/500000)⟩,
   ⟨areaIndex (2,5,9),true,(349131/1000000)⟩, ⟨areaIndex (2,8,9),true,(176737/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (3,4,7),true,(141531/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(102473/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(47439/500000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(31193/200000)⟩,
   ⟨areaIndex (4,5,8),false,(79607/200000)⟩, ⟨areaIndex (4,5,9),true,(75843/250000)⟩, ⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(19661/62500)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(29343/250000)⟩, ⟨areaIndex (7,8,9),true,(64291/500000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpppStage2
