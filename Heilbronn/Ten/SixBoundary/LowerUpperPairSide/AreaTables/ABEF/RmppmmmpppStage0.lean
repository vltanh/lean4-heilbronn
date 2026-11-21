module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(72921/100000)), ((212863/1000000),(796491/1000000)), ((223461/1000000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(593619/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,5,9),false,(212206567/250000000)⟩,
   ⟨areaIndex (2,4,9),false,(157216741559/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,8),false,(164201004341/200000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (212206567/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (157216741559/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (164201004341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms47 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation48 : Relation := .fan (0,1,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 5 0 3 4 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 7 0 1 2 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 9 0 1 3 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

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
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 51, 19],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[71, 57, 70, 62, 14],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 53, 61, 58, 11],⟨areaIndex (0,4,7),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 3,[48, 27, 47, 29, 4],⟨areaIndex (1,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 28, 40, 30, 5],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 5,[70, 23, 61, 37, 8],⟨areaIndex (0,4,8),true,(115113/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 25, 57, 33, 5],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 38, 63, 53, 12],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩,
   .regular ⟨.polynomial 8,[36, 59, 29, 67, 33, 63, 7],⟨areaIndex (3,5,9),true,(119147/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 76, 65, 57, 1, 51, 22],⟨areaIndex (1,7,9),true,(22727/200000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 49, 38, 58, 46, 52, 14],⟨areaIndex (1,3,7),true,(51373/500000)⟩⟩, .regular ⟨.polynomial 11,[52, 2, 29, 55, 51, 35, 12],⟨areaIndex (1,8,9),true,(32409/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(32409/250000)⟩, ⟨areaIndex (1,3,7),true,(51373/500000)⟩, ⟨areaIndex (1,7,9),true,(22727/200000)⟩,
   ⟨areaIndex (3,5,9),true,(119147/1000000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩,
   ⟨areaIndex (0,4,8),true,(115113/1000000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (1,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (0,4,7),true,(114959/1000000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 3, 30, 48, 43, 36, 13],⟨areaIndex (2,8,9),true,(32409/250000)⟩⟩, .regular ⟨.polynomial 13,[70, 36, 66, 39, 69, 37, 13],⟨areaIndex (0,3,8),true,(117313/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 68, 70, 38, 72, 36, 24],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩, .regular ⟨.polynomial 15,[78, 12, 48],⟨areaIndex (0,2,4),true,(300959/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 10, 42],⟨areaIndex (0,3,4),true,(162713/500000)⟩⟩, .regular ⟨.polynomial 17,[76, 68, 10],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 59, 44],⟨areaIndex (1,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 19,[60, 7, 37],⟨areaIndex (1,4,9),true,(78909/250000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 10, 37],⟨areaIndex (1,5,9),true,(59927/200000)⟩⟩, .regular ⟨.polynomial 21,[16, 53, 47],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 9, 40],⟨areaIndex (2,4,9),true,(78909/250000)⟩⟩, .regular ⟨.polynomial 23,[45, 41, 8],⟨areaIndex (4,5,9),true,(37849/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(37849/125000)⟩, ⟨areaIndex (2,4,9),true,(78909/250000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (1,5,9),true,(59927/200000)⟩, ⟨areaIndex (1,4,9),true,(78909/250000)⟩, ⟨areaIndex (1,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,4),true,(162713/500000)⟩, ⟨areaIndex (0,2,4),true,(300959/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(14599/125000)⟩, ⟨areaIndex (0,3,8),true,(117313/1000000)⟩, ⟨areaIndex (2,8,9),true,(32409/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 25,[60],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[43, 16, 86, 94, 81, 65, 51],⟨areaIndex (5,7,8),true,(56323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[43, 70, 25, 95, 90, 75, 60],⟨areaIndex (2,7,8),true,(113701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[41, 0, 81, 92, 11, 64, 52],⟨areaIndex (3,7,9),true,(120023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[39, 0, 81, 89, 13, 86],⟨areaIndex (0,4,7),true,(30111/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[40, 1, 82, 90, 88, 59, 7],⟨areaIndex (4,5,7),true,(69881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[41, 2, 83, 91, 40, 57],⟨areaIndex (4,7,9),false,(330587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[40, 50, 84, 88, 19, 57, 56],⟨areaIndex (3,7,8),true,(95569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[40, 2, 73, 76, 84, 12, 70],⟨areaIndex (2,3,7),true,(29711/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[41, 3, 74, 77, 81, 12, 64],⟨areaIndex (2,7,9),true,(34027/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(34027/250000)⟩, ⟨areaIndex (2,3,7),true,(29711/200000)⟩, ⟨areaIndex (3,7,8),true,(95569/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(330587/500000)⟩, ⟨areaIndex (4,5,7),true,(69881/500000)⟩, ⟨areaIndex (0,4,7),true,(30111/250000)⟩,
   ⟨areaIndex (3,7,9),true,(120023/1000000)⟩, ⟨areaIndex (2,7,8),true,(113701/1000000)⟩, ⟨areaIndex (5,7,8),true,(56323/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[9, 62, 68, 31, 11, 10],⟨areaIndex (2,5,8),false,(625289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[40, 55, 24, 69, 50, 48],⟨areaIndex (0,2,8),false,(47193/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[41, 56, 25, 70, 22, 94],⟨areaIndex (0,4,8),true,(117711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[42, 57, 26, 71, 87, 81, 29],⟨areaIndex (1,7,8),true,(95441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 12, 11, 70, 110, 108, 106],⟨areaIndex (0,1,7),true,(15083/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[42, 63, 65, 67, 100, 10, 96],⟨areaIndex (0,7,8),true,(9737/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[43, 64, 66, 68, 23, 86],⟨areaIndex (1,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[44, 65, 67, 69, 86, 23, 22],⟨areaIndex (1,8,9),true,(32271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[45, 66, 68, 70, 19, 18],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[46, 67, 69, 71, 80, 22, 74],⟨areaIndex (2,8,9),true,(158069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[47, 68, 70, 72, 16, 65, 63],⟨areaIndex (7,8,9),true,(126921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[14, 0, 65, 67, 104, 102, 100],⟨areaIndex (0,5,8),true,(59581/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(59581/500000)⟩, ⟨areaIndex (7,8,9),true,(126921/1000000)⟩, ⟨areaIndex (2,8,9),true,(158069/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(301689/500000)⟩, ⟨areaIndex (1,8,9),true,(32271/200000)⟩, ⟨areaIndex (1,3,8),true,(28369/250000)⟩,
   ⟨areaIndex (0,7,8),true,(9737/100000)⟩, ⟨areaIndex (0,1,7),true,(15083/125000)⟩, ⟨areaIndex (1,7,8),true,(95441/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(117711/1000000)⟩, ⟨areaIndex (0,2,8),false,(47193/62500)⟩, ⟨areaIndex (2,5,8),false,(625289/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[6, 68],⟨areaIndex (0,4,9),true,(34861/50000)⟩⟩, .regular ⟨.polynomial 27,[8, 18, 91],⟨areaIndex (0,1,4),true,(83527/250000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 8, 10],⟨areaIndex (0,1,8),true,(12539/40000)⟩⟩, .regular ⟨.polynomial 29,[114, 110, 16],⟨areaIndex (0,2,3),true,(66911/200000)⟩⟩,
   .regular ⟨.polynomial 30,[115, 21, 85],⟨areaIndex (0,2,4),true,(76611/250000)⟩⟩, .regular ⟨.polynomial 31,[116, 11, 24],⟨areaIndex (0,2,8),true,(304071/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[40, 15, 80],⟨areaIndex (0,3,4),true,(41003/125000)⟩⟩, .regular ⟨.polynomial 33,[114, 106, 25],⟨areaIndex (0,3,9),true,(306023/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 97, 82],⟨areaIndex (1,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 35,[99, 96, 25],⟨areaIndex (1,4,5),true,(162881/500000)⟩⟩,
   .regular ⟨.polynomial 36,[99, 14, 76],⟨areaIndex (1,4,9),true,(69471/200000)⟩⟩, .regular ⟨.polynomial 37,[98, 19, 31],⟨areaIndex (1,5,8),true,(301087/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(301087/1000000)⟩, ⟨areaIndex (1,4,9),true,(69471/200000)⟩, ⟨areaIndex (1,4,5),true,(162881/500000)⟩,
   ⟨areaIndex (1,3,4),true,(74869/250000)⟩, ⟨areaIndex (0,3,9),true,(306023/1000000)⟩, ⟨areaIndex (0,3,4),true,(41003/125000)⟩,
   ⟨areaIndex (0,2,8),true,(304071/1000000)⟩, ⟨areaIndex (0,2,4),true,(76611/250000)⟩, ⟨areaIndex (0,2,3),true,(66911/200000)⟩,
   ⟨areaIndex (0,1,8),true,(12539/40000)⟩, ⟨areaIndex (0,1,4),true,(83527/250000)⟩, ⟨areaIndex (0,4,9),true,(34861/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[93, 90, 28],⟨areaIndex (2,4,5),true,(162881/500000)⟩⟩, .regular ⟨.polynomial 39,[93, 15, 79],⟨areaIndex (2,4,9),true,(344069/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[92, 33, 34],⟨areaIndex (2,5,8),true,(319347/1000000)⟩⟩, .regular ⟨.polynomial 41,[93, 27, 80],⟨areaIndex (2,5,9),true,(80527/250000)⟩⟩,
   .regular ⟨.polynomial 42,[90, 30, 84],⟨areaIndex (3,4,7),true,(281569/1000000)⟩⟩, .regular ⟨.polynomial 43,[85, 83, 18],⟨areaIndex (4,7,9),true,(312921/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[136, 17, 16, 58, 79],⟨areaIndex (0,1,9),true,(113039/1000000)⟩⟩, .regular ⟨.polynomial 2,[12, 118, 126, 18, 76],⟨areaIndex (0,4,7),true,(30283/250000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 86, 19, 100, 71],⟨areaIndex (0,4,8),true,(118741/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 7, 20, 115, 74],⟨areaIndex (0,2,9),true,(57997/500000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 29, 21, 118, 0, 112, 83],⟨areaIndex (1,7,9),true,(132881/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 101, 6, 120, 113, 107, 45],⟨areaIndex (1,3,7),true,(131831/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(131831/1000000)⟩, ⟨areaIndex (1,7,9),true,(132881/1000000)⟩, ⟨areaIndex (0,2,9),true,(57997/500000)⟩,
   ⟨areaIndex (0,4,8),true,(118741/1000000)⟩, ⟨areaIndex (0,4,7),true,(30283/250000)⟩, ⟨areaIndex (0,1,9),true,(113039/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(312921/1000000)⟩, ⟨areaIndex (3,4,7),true,(281569/1000000)⟩, ⟨areaIndex (2,5,9),true,(80527/250000)⟩,
   ⟨areaIndex (2,5,8),true,(319347/1000000)⟩, ⟨areaIndex (2,4,9),true,(344069/1000000)⟩, ⟨areaIndex (2,4,5),true,(162881/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[129, 95, 125, 98, 23, 96, 72],⟨areaIndex (0,3,8),true,(117667/1000000)⟩⟩, .regular ⟨.polynomial 45,[117, 91, 97, 14, 13, 98, 73],⟨areaIndex (1,3,8),true,(117137/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[110, 92, 98, 12, 11, 99, 74],⟨areaIndex (2,3,8),true,(23757/200000)⟩⟩, .regular ⟨.polynomial 15,[138, 7, 108],⟨areaIndex (0,2,4),true,(76783/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 7, 102],⟨areaIndex (0,3,4),true,(5147/15625)⟩⟩, .regular ⟨.polynomial 18,[3, 118, 103],⟨areaIndex (1,3,4),true,(303137/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[117, 7, 95],⟨areaIndex (1,5,9),true,(318881/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 111, 105],⟨areaIndex (2,3,4),true,(60957/200000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (2,4,5),false,(139043/200000)⟩⟩, .regular ⟨.polynomial 25,[20],⟨areaIndex (2,3,4),false,(337119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[98, 10, 141, 41, 139, 24, 110],⟨areaIndex (4,5,7),true,(5723/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[98, 125, 15, 42, 31, 133, 3],⟨areaIndex (2,3,7),true,(37617/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(37617/250000)⟩, ⟨areaIndex (4,5,7),true,(5723/40000)⟩, ⟨areaIndex (2,3,4),false,(337119/500000)⟩,
   ⟨areaIndex (2,4,5),false,(139043/200000)⟩, ⟨areaIndex (2,3,4),true,(60957/200000)⟩, ⟨areaIndex (1,5,9),true,(318881/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(303137/1000000)⟩, ⟨areaIndex (0,3,4),true,(5147/15625)⟩, ⟨areaIndex (0,2,4),true,(76783/250000)⟩,
   ⟨areaIndex (2,3,8),true,(23757/200000)⟩, ⟨areaIndex (1,3,8),true,(117137/1000000)⟩, ⟨areaIndex (0,3,8),true,(117667/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[99, 126, 16, 43, 30, 131, 116],⟨areaIndex (2,7,8),true,(29123/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[99, 1, 144, 148, 37, 22, 109],⟨areaIndex (5,7,8),true,(120783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[48, 1, 44, 149, 30, 121, 109],⟨areaIndex (3,7,9),true,(15733/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[96, 0, 138, 146, 10, 38],⟨areaIndex (0,4,7),true,(24259/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[94, 5, 127, 130, 135, 120, 25],⟨areaIndex (2,7,8),true,(116877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[95, 6, 128, 131, 135, 27, 25],⟨areaIndex (2,7,9),true,(28731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 116, 122, 15, 138, 18, 132],⟨areaIndex (1,7,8),true,(24589/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[94, 109, 45, 123, 15, 42],⟨areaIndex (0,4,8),true,(59411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[47, 6, 3, 122, 162, 160, 41],⟨areaIndex (0,1,7),true,(63491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[95, 110, 3, 123, 18, 117, 116],⟨areaIndex (3,7,8),true,(3833/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[95, 116, 118, 120, 153, 6, 149],⟨areaIndex (0,7,8),true,(19501/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[96, 117, 119, 121, 138, 36, 16],⟨areaIndex (1,8,9),true,(169471/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(169471/1000000)⟩, ⟨areaIndex (0,7,8),true,(19501/200000)⟩, ⟨areaIndex (3,7,8),true,(3833/40000)⟩,
   ⟨areaIndex (0,1,7),true,(63491/500000)⟩, ⟨areaIndex (0,4,8),true,(59411/500000)⟩, ⟨areaIndex (1,7,8),true,(24589/250000)⟩,
   ⟨areaIndex (2,7,9),true,(28731/200000)⟩, ⟨areaIndex (2,7,8),true,(116877/1000000)⟩, ⟨areaIndex (0,4,7),true,(24259/200000)⟩,
   ⟨areaIndex (3,7,9),true,(15733/125000)⟩, ⟨areaIndex (5,7,8),true,(120783/1000000)⟩, ⟨areaIndex (2,7,8),true,(29123/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[97, 118, 120, 122, 71, 15],⟨areaIndex (2,5,8),false,(120417/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[98, 119, 121, 123, 132, 35, 33],⟨areaIndex (2,8,9),true,(169461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[99, 120, 122, 124, 11, 32, 115],⟨areaIndex (7,8,9),true,(33313/250000)⟩⟩, .regular ⟨.polynomial 26,[4, 119],⟨areaIndex (0,4,9),true,(139471/200000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 12, 142],⟨areaIndex (0,1,4),true,(341277/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 6, 10],⟨areaIndex (0,1,8),true,(322843/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[165, 161, 18],⟨areaIndex (0,2,3),true,(84117/250000)⟩⟩, .regular ⟨.polynomial 30,[166, 15, 136],⟨areaIndex (0,2,4),true,(61459/200000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 12, 130],⟨areaIndex (0,3,4),true,(329489/1000000)⟩⟩, .regular ⟨.polynomial 33,[164, 156, 18],⟨areaIndex (0,3,9),true,(38983/125000)⟩⟩,
   .regular ⟨.polynomial 35,[148, 145, 23],⟨areaIndex (1,4,5),true,(13163/40000)⟩⟩, .regular ⟨.polynomial 36,[148, 11, 125],⟨areaIndex (1,4,9),true,(355471/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(355471/1000000)⟩, ⟨areaIndex (1,4,5),true,(13163/40000)⟩, ⟨areaIndex (0,3,9),true,(38983/125000)⟩,
   ⟨areaIndex (0,3,4),true,(329489/1000000)⟩, ⟨areaIndex (0,2,4),true,(61459/200000)⟩, ⟨areaIndex (0,2,3),true,(84117/250000)⟩,
   ⟨areaIndex (0,1,8),true,(322843/1000000)⟩, ⟨areaIndex (0,1,4),true,(341277/1000000)⟩, ⟨areaIndex (0,4,9),true,(139471/200000)⟩,
   ⟨areaIndex (7,8,9),true,(33313/250000)⟩, ⟨areaIndex (2,8,9),true,(169461/1000000)⟩, ⟨areaIndex (2,5,8),false,(120417/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[147, 17, 22],⟨areaIndex (1,5,8),true,(312139/1000000)⟩⟩, .regular ⟨.polynomial 38,[142, 139, 26],⟨areaIndex (2,4,5),true,(13163/40000)⟩⟩,
   .regular ⟨.polynomial 39,[142, 12, 128],⟨areaIndex (2,4,9),true,(355461/1000000)⟩⟩, .regular ⟨.polynomial 40,[141, 22, 25],⟨areaIndex (2,5,8),true,(16533/50000)⟩⟩,
   .regular ⟨.polynomial 41,[142, 22, 129],⟨areaIndex (2,5,9),true,(65931/200000)⟩⟩, .regular ⟨.polynomial 42,[139, 19, 133],⟨areaIndex (3,4,7),true,(11273/40000)⟩⟩,
   .regular ⟨.polynomial 43,[134, 132, 15],⟨areaIndex (4,7,9),true,(79813/250000)⟩⟩, .regular ⟨.polynomial 1,[185, 15, 14, 45, 128],⟨areaIndex (0,1,9),true,(118469/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 167, 175, 16, 125],⟨areaIndex (0,4,7),true,(121321/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 135, 17, 149, 120],⟨areaIndex (0,4,8),true,(59429/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 7, 18, 164, 123],⟨areaIndex (0,2,9),true,(59803/500000)⟩⟩, .regular ⟨.polynomial 9,[8, 26, 19, 167, 0, 161, 132],⟨areaIndex (1,7,9),true,(137383/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(137383/1000000)⟩, ⟨areaIndex (0,2,9),true,(59803/500000)⟩, ⟨areaIndex (0,4,8),true,(59429/500000)⟩,
   ⟨areaIndex (0,4,7),true,(121321/1000000)⟩, ⟨areaIndex (0,1,9),true,(118469/1000000)⟩, ⟨areaIndex (4,7,9),true,(79813/250000)⟩,
   ⟨areaIndex (3,4,7),true,(11273/40000)⟩, ⟨areaIndex (2,5,9),true,(65931/200000)⟩, ⟨areaIndex (2,5,8),true,(16533/50000)⟩,
   ⟨areaIndex (2,4,9),true,(355461/1000000)⟩, ⟨areaIndex (2,4,5),true,(13163/40000)⟩, ⟨areaIndex (1,5,8),true,(312139/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[42, 150, 6, 169, 162, 156, 39],⟨areaIndex (1,3,7),true,(26779/200000)⟩⟩, .regular ⟨.polynomial 13,[178, 144, 174, 147, 21, 145, 121],⟨areaIndex (0,3,8),true,(58841/500000)⟩⟩,
   .regular ⟨.polynomial 45,[166, 140, 146, 14, 13, 147, 122],⟨areaIndex (1,3,8),true,(119247/1000000)⟩⟩, .regular ⟨.polynomial 46,[159, 141, 147, 12, 11, 148, 123],⟨areaIndex (2,3,8),true,(30321/250000)⟩⟩,
   .regular ⟨.polynomial 15,[187, 7, 157],⟨areaIndex (0,2,4),true,(307321/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 7, 151],⟨areaIndex (0,3,4),true,(16477/50000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 167, 152],⟨areaIndex (1,3,4),true,(305247/1000000)⟩⟩, .regular ⟨.polynomial 20,[166, 7, 144],⟨areaIndex (1,5,9),true,(323383/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 160, 154],⟨areaIndex (2,3,4),true,(76821/250000)⟩⟩, .support 47 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [15, 47] ⟨areaIndex (2,4,7),true,(1201/12500)⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(173179/250000)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (2,3,4),false,(26837/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(26837/40000)⟩, ⟨areaIndex (2,4,5),false,(173179/250000)⟩, ⟨areaIndex (2,4,7),true,(1201/12500)⟩,
   ⟨areaIndex (2,3,4),true,(76821/250000)⟩, ⟨areaIndex (1,5,9),true,(323383/1000000)⟩, ⟨areaIndex (1,3,4),true,(305247/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(16477/50000)⟩, ⟨areaIndex (0,2,4),true,(307321/1000000)⟩, ⟨areaIndex (2,3,8),true,(30321/250000)⟩,
   ⟨areaIndex (1,3,8),true,(119247/1000000)⟩, ⟨areaIndex (0,3,8),true,(58841/500000)⟩, ⟨areaIndex (1,3,7),true,(26779/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[148, 11, 191, 39, 189, 25, 160],⟨areaIndex (4,5,7),true,(3619/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[148, 175, 16, 40, 30, 183, 4],⟨areaIndex (2,3,7),true,(76331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[148, 0, 193, 197, 86, 22, 158],⟨areaIndex (5,7,8),true,(122017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[97, 46, 40, 198, 29, 170, 158],⟨areaIndex (3,7,9),true,(126877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[145, 0, 187, 195, 10, 36],⟨areaIndex (0,4,7),true,(121327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[143, 4, 176, 179, 184, 169, 25],⟨areaIndex (2,7,8),true,(118071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[144, 5, 177, 180, 184, 27, 25],⟨areaIndex (2,7,9),true,(145653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 165, 171, 15, 187, 18, 181],⟨areaIndex (1,7,8),true,(24667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[143, 158, 42, 172, 15, 40],⟨areaIndex (0,4,8),true,(118861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[44, 6, 3, 171, 211, 209, 39],⟨areaIndex (0,1,7),true,(64251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[45, 7, 4, 172, 11, 174],⟨areaIndex (2,4,7),false,(53871/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[145, 160, 4, 173, 19, 167, 166],⟨areaIndex (3,7,8),true,(48049/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(48049/500000)⟩, ⟨areaIndex (2,4,7),false,(53871/125000)⟩, ⟨areaIndex (0,1,7),true,(64251/500000)⟩,
   ⟨areaIndex (0,4,8),true,(118861/1000000)⟩, ⟨areaIndex (1,7,8),true,(24667/250000)⟩, ⟨areaIndex (2,7,9),true,(145653/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(118071/1000000)⟩, ⟨areaIndex (0,4,7),true,(121327/1000000)⟩, ⟨areaIndex (3,7,9),true,(126877/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(122017/1000000)⟩, ⟨areaIndex (2,3,7),true,(76331/500000)⟩, ⟨areaIndex (4,5,7),true,(3619/25000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[145, 166, 168, 170, 203, 7, 199],⟨areaIndex (0,7,8),true,(9751/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[146, 167, 169, 171, 188, 37, 17],⟨areaIndex (1,8,9),true,(4287/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[147, 168, 170, 172, 121, 15],⟨areaIndex (2,5,8),false,(601687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[148, 169, 171, 173, 182, 36, 34],⟨areaIndex (2,8,9),true,(172477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[149, 170, 172, 174, 12, 33, 165],⟨areaIndex (7,8,9),true,(67211/500000)⟩⟩, .regular ⟨.polynomial 26,[4, 169],⟨areaIndex (0,4,9),true,(8717/12500)⟩⟩,
   .regular ⟨.polynomial 48,[8, 209, 29],⟨areaIndex (0,1,3),true,(355397/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 14, 193],⟨areaIndex (0,1,4),true,(342829/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 7, 12],⟨areaIndex (0,1,8),true,(8117/25000)⟩⟩, .regular ⟨.polynomial 29,[216, 212, 19],⟨areaIndex (0,2,3),true,(169331/500000)⟩⟩,
   .regular ⟨.polynomial 32,[32, 13, 180],⟨areaIndex (0,3,4),true,(329543/1000000)⟩⟩, .regular ⟨.polynomial 33,[214, 206, 19],⟨areaIndex (0,3,9),true,(312877/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(312877/1000000)⟩, ⟨areaIndex (0,3,4),true,(329543/1000000)⟩, ⟨areaIndex (0,2,3),true,(169331/500000)⟩,
   ⟨areaIndex (0,1,8),true,(8117/25000)⟩, ⟨areaIndex (0,1,4),true,(342829/1000000)⟩, ⟨areaIndex (0,1,3),true,(355397/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(8717/12500)⟩, ⟨areaIndex (7,8,9),true,(67211/500000)⟩, ⟨areaIndex (2,8,9),true,(172477/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(601687/1000000)⟩, ⟨areaIndex (1,8,9),true,(4287/25000)⟩, ⟨areaIndex (0,7,8),true,(9751/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[198, 195, 23],⟨areaIndex (1,4,5),true,(8269/25000)⟩⟩, .regular ⟨.polynomial 36,[198, 11, 175],⟨areaIndex (1,4,9),true,(8937/25000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 188, 25],⟨areaIndex (2,4,5),true,(4173/12500)⟩⟩, .regular ⟨.polynomial 39,[191, 11, 177],⟨areaIndex (2,4,9),true,(358477/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[190, 22, 25],⟨areaIndex (2,5,8),true,(10409/31250)⟩⟩, .regular ⟨.polynomial 41,[191, 22, 178],⟨areaIndex (2,5,9),true,(331653/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[188, 18, 182],⟨areaIndex (3,4,7),true,(141049/500000)⟩⟩, .regular ⟨.polynomial 43,[183, 181, 14],⟨areaIndex (4,7,9),true,(160211/500000)⟩⟩,
   .regular ⟨.polynomial 1,[234, 14, 12, 45, 177],⟨areaIndex (0,1,9),true,(120079/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 5, 15, 211, 170],⟨areaIndex (0,2,9),true,(30163/250000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 24, 16, 214, 0, 208, 179],⟨areaIndex (1,7,9),true,(138547/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 197, 4, 231, 226, 8, 142],⟨areaIndex (0,4,7),true,(24391/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(24391/200000)⟩, ⟨areaIndex (1,7,9),true,(138547/1000000)⟩, ⟨areaIndex (0,2,9),true,(30163/250000)⟩,
   ⟨areaIndex (0,1,9),true,(120079/1000000)⟩, ⟨areaIndex (4,7,9),true,(160211/500000)⟩, ⟨areaIndex (3,4,7),true,(141049/500000)⟩,
   ⟨areaIndex (2,5,9),true,(331653/1000000)⟩, ⟨areaIndex (2,5,8),true,(10409/31250)⟩, ⟨areaIndex (2,4,9),true,(358477/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(4173/12500)⟩, ⟨areaIndex (1,4,9),true,(8937/25000)⟩, ⟨areaIndex (1,4,5),true,(8269/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 44,[41, 198, 5, 217, 210, 204, 37],⟨areaIndex (1,3,7),true,(67349/500000)⟩⟩, .regular ⟨.polynomial 50,[239, 5, 215, 1, 3, 211, 26],⟨areaIndex (0,1,9),true,(121497/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 188, 48, 12, 17, 195, 178],⟨areaIndex (1,3,8),true,(59829/500000)⟩⟩, .regular ⟨.polynomial 46,[207, 189, 195, 11, 10, 196, 171],⟨areaIndex (2,3,8),true,(121883/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[235, 4, 42],⟨areaIndex (0,2,4),true,(62207/200000)⟩⟩, .regular ⟨.polynomial 18,[2, 214, 199],⟨areaIndex (1,3,4),true,(152829/500000)⟩⟩,
   .regular ⟨.polynomial 20,[213, 7, 191],⟨areaIndex (1,5,9),true,(324547/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 207, 201],⟨areaIndex (2,3,4),true,(307883/1000000)⟩⟩,
   .support 47 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 44] ⟨areaIndex (2,4,7),true,(48543/500000)⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(692117/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19],⟨areaIndex (2,3,4),false,(8327/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[195, 10, 238, 37, 236, 22, 207],⟨areaIndex (4,5,7),true,(145259/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(145259/1000000)⟩, ⟨areaIndex (2,3,4),false,(8327/12500)⟩, ⟨areaIndex (2,4,5),false,(692117/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(48543/500000)⟩, ⟨areaIndex (2,3,4),true,(307883/1000000)⟩, ⟨areaIndex (1,5,9),true,(324547/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(152829/500000)⟩, ⟨areaIndex (0,2,4),true,(62207/200000)⟩, ⟨areaIndex (2,3,8),true,(121883/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(59829/500000)⟩, ⟨areaIndex (0,1,9),true,(121497/1000000)⟩, ⟨areaIndex (1,3,7),true,(67349/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[195, 222, 12, 38, 26, 230, 4],⟨areaIndex (2,3,7),true,(38347/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[195, 0, 240, 244, 133, 20, 205],⟨areaIndex (5,7,8),true,(122289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[144, 44, 37, 245, 26, 217, 205],⟨areaIndex (3,7,9),true,(127381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[189, 3, 222, 225, 230, 215, 22],⟨areaIndex (2,7,8),true,(118327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[190, 4, 223, 226, 230, 24, 22],⟨areaIndex (2,7,9),true,(73091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 211, 217, 13, 233, 16, 227],⟨areaIndex (1,7,8),true,(98821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[189, 204, 38, 218, 13, 36],⟨areaIndex (0,4,8),true,(119301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[40, 5, 3, 217, 257, 255, 34],⟨areaIndex (0,1,7),true,(128809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[190, 205, 3, 218, 16, 212, 211],⟨areaIndex (3,7,8),true,(24041/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[190, 211, 213, 215, 248, 21, 244],⟨areaIndex (0,7,8),true,(9761/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[191, 212, 214, 216, 233, 32, 15],⟨areaIndex (1,8,9),true,(34397/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[192, 213, 215, 217, 166, 13],⟨areaIndex (2,5,8),false,(601591/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(601591/1000000)⟩, ⟨areaIndex (1,8,9),true,(34397/200000)⟩, ⟨areaIndex (0,7,8),true,(9761/100000)⟩,
   ⟨areaIndex (3,7,8),true,(24041/250000)⟩, ⟨areaIndex (0,1,7),true,(128809/1000000)⟩, ⟨areaIndex (0,4,8),true,(119301/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(98821/1000000)⟩, ⟨areaIndex (2,7,9),true,(73091/500000)⟩, ⟨areaIndex (2,7,8),true,(118327/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(127381/1000000)⟩, ⟨areaIndex (5,7,8),true,(122289/1000000)⟩, ⟨areaIndex (2,3,7),true,(38347/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[193, 214, 216, 218, 227, 32, 30],⟨areaIndex (2,8,9),true,(43319/250000)⟩⟩, .regular ⟨.polynomial 26,[3, 213],⟨areaIndex (0,4,9),true,(34873/50000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 253, 25],⟨areaIndex (0,1,3),true,(356507/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 5, 9],⟨areaIndex (0,1,8),true,(8131/25000)⟩⟩,
   .regular ⟨.polynomial 29,[259, 255, 15],⟨areaIndex (0,2,3),true,(84847/250000)⟩⟩, .regular ⟨.polynomial 32,[75, 10, 223],⟨areaIndex (0,3,4),true,(329983/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[257, 249, 15],⟨areaIndex (0,3,9),true,(313381/1000000)⟩⟩, .regular ⟨.polynomial 35,[241, 238, 19],⟨areaIndex (1,4,5),true,(331259/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[241, 9, 218],⟨areaIndex (1,4,9),true,(71597/200000)⟩⟩, .regular ⟨.polynomial 38,[24, 231, 21],⟨areaIndex (2,4,5),true,(67069/200000)⟩⟩,
   .regular ⟨.polynomial 39,[234, 9, 220],⟨areaIndex (2,4,9),true,(89819/250000)⟩⟩, .regular ⟨.polynomial 40,[233, 19, 21],⟨areaIndex (2,5,8),true,(20851/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(20851/62500)⟩, ⟨areaIndex (2,4,9),true,(89819/250000)⟩, ⟨areaIndex (2,4,5),true,(67069/200000)⟩,
   ⟨areaIndex (1,4,9),true,(71597/200000)⟩, ⟨areaIndex (1,4,5),true,(331259/1000000)⟩, ⟨areaIndex (0,3,9),true,(313381/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(329983/1000000)⟩, ⟨areaIndex (0,2,3),true,(84847/250000)⟩, ⟨areaIndex (0,1,8),true,(8131/25000)⟩,
   ⟨areaIndex (0,1,3),true,(356507/1000000)⟩, ⟨areaIndex (0,4,9),true,(34873/50000)⟩, ⟨areaIndex (2,8,9),true,(43319/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[234, 19, 221],⟨areaIndex (2,5,9),true,(166091/500000)⟩⟩, .regular ⟨.polynomial 42,[231, 16, 225],⟨areaIndex (3,4,7),true,(70541/250000)⟩⟩,
   .regular ⟨.polynomial 7,[36, 3, 12, 252, 211],⟨areaIndex (0,2,9),true,(121339/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 19, 13, 255, 0, 249, 220],⟨areaIndex (1,7,9),true,(138871/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 238, 2, 272, 267, 6, 183],⟨areaIndex (0,4,7),true,(61107/500000)⟩⟩, .regular ⟨.polynomial 44,[35, 239, 3, 258, 251, 245, 31],⟨areaIndex (1,3,7),true,(134879/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[267, 233, 263, 236, 16, 234, 210],⟨areaIndex (0,3,8),true,(117693/1000000)⟩⟩, .regular ⟨.polynomial 51,[16, 229, 0, 10, 15, 236, 219],⟨areaIndex (1,3,8),true,(119907/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[248, 230, 236, 9, 8, 237, 212],⟨areaIndex (2,3,8),true,(122029/1000000)⟩⟩, .regular ⟨.polynomial 15,[276, 4, 36],⟨areaIndex (0,2,4),true,(3123/10000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 255, 240],⟨areaIndex (1,3,4),true,(305907/1000000)⟩⟩, .regular ⟨.polynomial 20,[254, 7, 232],⟨areaIndex (1,5,9),true,(324871/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(324871/1000000)⟩, ⟨areaIndex (1,3,4),true,(305907/1000000)⟩, ⟨areaIndex (0,2,4),true,(3123/10000)⟩,
   ⟨areaIndex (2,3,8),true,(122029/1000000)⟩, ⟨areaIndex (1,3,8),true,(119907/1000000)⟩, ⟨areaIndex (0,3,8),true,(117693/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(134879/1000000)⟩, ⟨areaIndex (0,4,7),true,(61107/500000)⟩, ⟨areaIndex (1,7,9),true,(138871/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(121339/1000000)⟩, ⟨areaIndex (3,4,7),true,(70541/250000)⟩, ⟨areaIndex (2,5,9),true,(166091/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[3, 248, 242],⟨areaIndex (2,3,4),true,(308029/1000000)⟩⟩, .support 47 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [11, 38] ⟨areaIndex (2,4,7),true,(98423/1000000)⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(691971/1000000)⟩⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (2,3,4),false,(132931/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[236, 10, 279, 32, 277, 20, 248],⟨areaIndex (4,5,7),true,(4543/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[236, 263, 12, 33, 24, 271, 4],⟨areaIndex (2,3,7),true,(15357/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[236, 0, 281, 285, 174, 18, 246],⟨areaIndex (5,7,8),true,(122349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[185, 39, 33, 286, 24, 258, 246],⟨areaIndex (3,7,9),true,(25507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[230, 3, 263, 266, 271, 256, 20],⟨areaIndex (2,7,8),true,(118383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[231, 4, 264, 267, 271, 22, 20],⟨areaIndex (2,7,9),true,(73161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 252, 258, 13, 274, 16, 268],⟨areaIndex (1,7,8),true,(98859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[230, 245, 34, 259, 13, 33],⟨areaIndex (0,4,8),true,(59731/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(59731/500000)⟩, ⟨areaIndex (1,7,8),true,(98859/1000000)⟩, ⟨areaIndex (2,7,9),true,(73161/500000)⟩,
   ⟨areaIndex (2,7,8),true,(118383/1000000)⟩, ⟨areaIndex (3,7,9),true,(25507/200000)⟩, ⟨areaIndex (5,7,8),true,(122349/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(15357/100000)⟩, ⟨areaIndex (4,5,7),true,(4543/31250)⟩, ⟨areaIndex (2,3,4),false,(132931/200000)⟩,
   ⟨areaIndex (2,4,5),false,(691971/1000000)⟩, ⟨areaIndex (2,4,7),true,(98423/1000000)⟩, ⟨areaIndex (2,3,4),true,(308029/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[36, 5, 3, 258, 298, 296, 32],⟨areaIndex (0,1,7),true,(128901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[231, 246, 3, 259, 16, 253, 252],⟨areaIndex (3,7,8),true,(4809/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[231, 252, 254, 256, 289, 21, 285],⟨areaIndex (0,7,8),true,(97651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[232, 253, 255, 257, 274, 30, 15],⟨areaIndex (1,8,9),true,(172117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[233, 254, 256, 258, 207, 13],⟨areaIndex (2,5,8),false,(18799/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[234, 255, 257, 259, 268, 30, 28],⟨areaIndex (2,8,9),true,(173487/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 254],⟨areaIndex (0,4,9),true,(697501/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 294, 25],⟨areaIndex (0,1,3),true,(17839/50000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 5, 9],⟨areaIndex (0,1,8),true,(325411/1000000)⟩⟩, .regular ⟨.polynomial 29,[300, 296, 15],⟨areaIndex (0,2,3),true,(33957/100000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 10, 264],⟨areaIndex (0,3,4),true,(66031/200000)⟩⟩, .regular ⟨.polynomial 33,[298, 290, 15],⟨areaIndex (0,3,9),true,(62707/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(62707/200000)⟩, ⟨areaIndex (0,3,4),true,(66031/200000)⟩, ⟨areaIndex (0,2,3),true,(33957/100000)⟩,
   ⟨areaIndex (0,1,8),true,(325411/1000000)⟩, ⟨areaIndex (0,1,3),true,(17839/50000)⟩, ⟨areaIndex (0,4,9),true,(697501/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(173487/1000000)⟩, ⟨areaIndex (2,5,8),false,(18799/31250)⟩, ⟨areaIndex (1,8,9),true,(172117/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(97651/1000000)⟩, ⟨areaIndex (3,7,8),true,(4809/50000)⟩, ⟨areaIndex (0,1,7),true,(128901/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[282, 279, 19],⟨areaIndex (1,4,5),true,(20711/62500)⟩⟩, .regular ⟨.polynomial 36,[282, 9, 259],⟨areaIndex (1,4,9),true,(358117/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 272, 21],⟨areaIndex (2,4,5),true,(336799/1000000)⟩⟩, .regular ⟨.polynomial 39,[275, 9, 261],⟨areaIndex (2,4,9),true,(359487/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[274, 19, 21],⟨areaIndex (2,5,8),true,(83433/250000)⟩⟩, .regular ⟨.polynomial 41,[275, 19, 262],⟨areaIndex (2,5,9),true,(166161/500000)⟩⟩,
   .regular ⟨.polynomial 42,[272, 16, 266],⟨areaIndex (3,4,7),true,(14109/50000)⟩⟩, .regular ⟨.polynomial 49,[8, 277, 0, 311, 306, 4, 222],⟨areaIndex (0,4,7),true,(61213/500000)⟩⟩,
   .regular ⟨.polynomial 44,[33, 278, 1, 297, 290, 284, 29],⟨areaIndex (1,3,7),true,(134943/1000000)⟩⟩, .regular ⟨.polynomial 13,[306, 272, 302, 275, 14, 273, 249],⟨areaIndex (0,3,8),true,(58849/500000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 268, 0, 8, 13, 275, 258],⟨areaIndex (1,3,8),true,(119973/1000000)⟩⟩, .regular ⟨.polynomial 46,[287, 269, 275, 7, 6, 276, 251],⟨areaIndex (2,3,8),true,(24413/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(24413/200000)⟩, ⟨areaIndex (1,3,8),true,(119973/1000000)⟩, ⟨areaIndex (0,3,8),true,(58849/500000)⟩,
   ⟨areaIndex (1,3,7),true,(134943/1000000)⟩, ⟨areaIndex (0,4,7),true,(61213/500000)⟩, ⟨areaIndex (3,4,7),true,(14109/50000)⟩,
   ⟨areaIndex (2,5,9),true,(166161/500000)⟩, ⟨areaIndex (2,5,8),true,(83433/250000)⟩, ⟨areaIndex (2,4,9),true,(359487/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(336799/1000000)⟩, ⟨areaIndex (1,4,9),true,(358117/1000000)⟩, ⟨areaIndex (1,4,5),true,(20711/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 15,[315, 4, 34],⟨areaIndex (0,2,4),true,(313849/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 294, 279],⟨areaIndex (1,3,4),true,(305973/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 286, 280],⟨areaIndex (2,3,4),true,(61613/200000)⟩⟩, .support 47 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [8, 35] ⟨areaIndex (2,4,7),true,(24711/250000)⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(138387/200000)⟩⟩, .regular ⟨.polynomial 25,[14],⟨areaIndex (2,3,4),false,(663201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[274, 9, 317, 29, 315, 17, 286],⟨areaIndex (4,5,7),true,(2272/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[274, 301, 11, 30, 21, 309, 4],⟨areaIndex (2,3,7),true,(7681/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[274, 0, 319, 323, 212, 15, 284],⟨areaIndex (5,7,8),true,(61181/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[223, 36, 30, 324, 21, 296, 284],⟨areaIndex (3,7,9),true,(5103/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[268, 3, 301, 304, 309, 294, 17],⟨areaIndex (2,7,8),true,(23679/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[269, 4, 302, 305, 309, 19, 17],⟨areaIndex (2,7,9),true,(146359/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(146359/1000000)⟩, ⟨areaIndex (2,7,8),true,(23679/200000)⟩, ⟨areaIndex (3,7,9),true,(5103/40000)⟩,
   ⟨areaIndex (5,7,8),true,(61181/500000)⟩, ⟨areaIndex (2,3,7),true,(7681/50000)⟩, ⟨areaIndex (4,5,7),true,(2272/15625)⟩,
   ⟨areaIndex (2,3,4),false,(663201/1000000)⟩, ⟨areaIndex (2,4,5),false,(138387/200000)⟩, ⟨areaIndex (2,4,7),true,(24711/250000)⟩,
   ⟨areaIndex (2,3,4),true,(61613/200000)⟩, ⟨areaIndex (1,3,4),true,(305973/1000000)⟩, ⟨areaIndex (0,2,4),true,(313849/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[267, 282, 30, 296, 11, 29],⟨areaIndex (0,4,8),true,(2393/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[32, 4, 2, 295, 335, 333, 28],⟨areaIndex (0,1,7),true,(128929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[268, 283, 2, 296, 14, 290, 289],⟨areaIndex (3,7,8),true,(12023/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[268, 289, 291, 293, 326, 19, 322],⟨areaIndex (0,7,8),true,(19537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[269, 290, 292, 294, 303, 24, 22],⟨areaIndex (2,8,9),true,(173543/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 289],⟨areaIndex (0,4,9),true,(139507/200000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 5, 296],⟨areaIndex (0,3,4),true,(82587/250000)⟩⟩, .regular ⟨.polynomial 33,[330, 322, 9],⟨areaIndex (0,3,9),true,(12543/40000)⟩⟩,
   .regular ⟨.polynomial 35,[314, 311, 13],⟨areaIndex (1,4,5),true,(20713/62500)⟩⟩, .regular ⟨.polynomial 38,[17, 303, 14],⟨areaIndex (2,4,5),true,(84313/250000)⟩⟩,
   .regular ⟨.polynomial 39,[306, 5, 292],⟨areaIndex (2,4,9),true,(359543/1000000)⟩⟩, .regular ⟨.polynomial 40,[305, 12, 14],⟨areaIndex (2,5,8),true,(333757/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(333757/1000000)⟩, ⟨areaIndex (2,4,9),true,(359543/1000000)⟩, ⟨areaIndex (2,4,5),true,(84313/250000)⟩,
   ⟨areaIndex (1,4,5),true,(20713/62500)⟩, ⟨areaIndex (0,3,9),true,(12543/40000)⟩, ⟨areaIndex (0,3,4),true,(82587/250000)⟩,
   ⟨areaIndex (0,4,9),true,(139507/200000)⟩, ⟨areaIndex (2,8,9),true,(173543/1000000)⟩, ⟨areaIndex (0,7,8),true,(19537/200000)⟩,
   ⟨areaIndex (3,7,8),true,(12023/125000)⟩, ⟨areaIndex (0,1,7),true,(128929/1000000)⟩, ⟨areaIndex (0,4,8),true,(2393/20000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[306, 12, 293],⟨areaIndex (2,5,9),true,(332359/1000000)⟩⟩, .regular ⟨.polynomial 42,[303, 10, 297],⟨areaIndex (3,4,7),true,(35273/125000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 308, 0, 342, 337, 4, 253],⟨areaIndex (0,4,7),true,(12251/100000)⟩⟩, .regular ⟨.polynomial 44,[25, 309, 1, 328, 321, 315, 22],⟨areaIndex (1,3,7),true,(134959/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[337, 303, 333, 306, 10, 304, 280],⟨areaIndex (0,3,8),true,(58851/500000)⟩⟩, .regular ⟨.polynomial 46,[317, 299, 305, 6, 5, 306, 281],⟨areaIndex (2,3,8),true,(61037/500000)⟩⟩,
   .regular ⟨.polynomial 15,[345, 3, 26],⟨areaIndex (0,2,4),true,(157177/500000)⟩⟩, .support 47 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [5, 25] ⟨areaIndex (2,4,7),true,(49623/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[300, 4, 343, 18, 341, 11, 312],⟨areaIndex (4,5,7),true,(145417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[247, 22, 17, 348, 13, 320, 308],⟨areaIndex (3,7,9),true,(25517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[292, 1, 325, 328, 333, 318, 10],⟨areaIndex (2,7,8),true,(59199/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[293, 2, 326, 329, 333, 12, 10],⟨areaIndex (2,7,9),true,(146369/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(146369/1000000)⟩, ⟨areaIndex (2,7,8),true,(59199/500000)⟩, ⟨areaIndex (3,7,9),true,(25517/200000)⟩,
   ⟨areaIndex (4,5,7),true,(145417/1000000)⟩, ⟨areaIndex (2,4,7),true,(49623/500000)⟩, ⟨areaIndex (0,2,4),true,(157177/500000)⟩,
   ⟨areaIndex (2,3,8),true,(61037/500000)⟩, ⟨areaIndex (0,3,8),true,(58851/500000)⟩, ⟨areaIndex (1,3,7),true,(134959/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(12251/100000)⟩, ⟨areaIndex (3,4,7),true,(35273/125000)⟩, ⟨areaIndex (2,5,9),true,(332359/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[291, 306, 19, 320, 5, 18],⟨areaIndex (0,4,8),true,(59857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[291, 306, 1, 319, 7, 313, 312],⟨areaIndex (3,7,8),true,(19237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[291, 312, 314, 316, 349, 11, 345],⟨areaIndex (0,7,8),true,(97699/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 2, 317],⟨areaIndex (0,3,4),true,(20651/62500)⟩⟩,
   .regular ⟨.polynomial 33,[351, 343, 6],⟨areaIndex (0,3,9),true,(62717/200000)⟩⟩, .regular ⟨.polynomial 38,[9, 323, 8],⟨areaIndex (2,4,5),true,(337663/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[320, 4, 314],⟨areaIndex (3,4,7),true,(56437/200000)⟩⟩, .regular ⟨.polynomial 49,[3, 325, 0, 359, 354, 1, 270],⟨areaIndex (0,4,7),true,(30643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[258, 9, 5, 359, 3, 331, 319],⟨areaIndex (3,7,9),true,(127587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[298, 319, 321, 323, 356, 1, 352],⟨areaIndex (0,7,8),true,(24427/250000)⟩⟩,
   .regular ⟨.polynomial 33,[357, 349, 1],⟨areaIndex (0,3,9),true,(313587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[261, 12, 1, 362, 0, 334, 322],⟨areaIndex (3,7,9),true,(31897/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(31897/250000)⟩, ⟨areaIndex (0,3,9),true,(313587/1000000)⟩, ⟨areaIndex (0,7,8),true,(24427/250000)⟩,
   ⟨areaIndex (3,7,9),true,(127587/1000000)⟩, ⟨areaIndex (0,4,7),true,(30643/250000)⟩, ⟨areaIndex (3,4,7),true,(56437/200000)⟩,
   ⟨areaIndex (2,4,5),true,(337663/1000000)⟩, ⟨areaIndex (0,3,9),true,(62717/200000)⟩, ⟨areaIndex (0,3,4),true,(20651/62500)⟩,
   ⟨areaIndex (0,7,8),true,(97699/1000000)⟩, ⟨areaIndex (3,7,8),true,(19237/200000)⟩, ⟨areaIndex (0,4,8),true,(59857/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 33,[359, 351, 0],⟨areaIndex (0,3,9),true,(78397/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(78397/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(78397/250000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpppStage0
